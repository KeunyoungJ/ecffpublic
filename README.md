# Elliptic Curves Over Finite Fields: Formula Verification

This repository contains SageMath code and notebooks for numerical checks of formulas involving elliptic curves over finite fields, Hurwitz class numbers, and the quantities

- `H_{4\ell,1}(a,p)`
- `H_{4\ell,\ell}(a,p)`
- `H^*_{n_1,1}(0,p)`
- `H^*_{n_1,2}(0,p)`

The main code is [ec_fp.py](ec_fp.py), and the main public-facing notebook is [ECFF_formula_verification.ipynb](ECFF_formula_verification.ipynb).

The notebook is organized so that the main formula checks are supported by simpler sanity checks first, including:

- counting `F_p`-isomorphism classes of elliptic curves
- checking Deuring's weighted formula

SageMath is required. To run the notebook without overwriting the original file:

```bash
jupyter nbconvert \
  --to notebook \
  --execute ECFF_formula_verification.ipynb \
  --output /tmp/ECFF_formula_verification.executed.ipynb \
  --ExecutePreprocessor.kernel_name=sagemath-10.4 \
  --ExecutePreprocessor.timeout=3600
```

In sandboxed environments, notebook execution may require elevated permissions because Jupyter needs local sockets and Sage may write cache files.

The notebook currently uses:

- `P_MIN, P_MAX = 5, 1000`
- `ELLS = (3, 5, 7)`
- `N1S = (2, 3, 4, 5)`
- `N1S_EVEN = (2, 4, 6, 8)`

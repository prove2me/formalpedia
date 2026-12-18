-- Prove2me | Theorems.hex_10.hex_9f.Thm_LeftoverQKD_lemma_4
-- name    : LeftoverQKD.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:51.426503+00:00
-- url     : https://prove2.me/theorems/109f4c67-a846-5a01-9ab4-ab468f105632
-- title:
--   Lemma 4 — variational form of the Bures seminorm: $\|R\|_\sigma=\inf\{\|Y\|_2: R=\mathrm{Re}(Y\sqrt\sigma)\}$
-- statement:
--   For every Hermitian $R$ and every positive semidefinite $\sigma$ (possibly singular) on a finite-dimensional space, the Bures seminorm of (A8) satisfies (A12)
--   $$\|R\|_\sigma=\inf\big\{\|Y\|_2:\ R=\mathrm{Re}(Y\sqrt\sigma)\big\},\qquad \mathrm{Re}(W)=\tfrac12(W+W^\dagger),$$
--   where $\|Y\|_2$ is the Hilbert–Schmidt norm; both sides are $+\infty$ when no $Y$ is feasible.
--
--   Differences from the source:
--   - encoding: $\|R\|_\sigma=\inf\{\|Y\|_2:\dots\}$ → the squared identity $\|R\|^2_\sigma=\inf\{\|Y\|_2^2:\dots\}$ in $[0,\infty]$; reason: squaring is an increasing bijection of $[0,\infty]$, so the two identities are equivalent
--   - encoding: for singular $\sigma$, $\|R\|^2_\sigma=\lim_{\tau\downarrow0}\|R\|^2_{\sigma+\tau I}$ → `buresSq σ R` $=\sup_{\tau>0}\|R\|^2_{\sigma+\tau I}$; reason: $\|R\|^2_{\sigma+\tau I}$ increases as $\tau\downarrow0$, so the limit is the supremum
-- source:
--   Tan, Regula, Tomamichel, Making the most of leftovers: Improved privacy amplification for quantum key distribution, arXiv:2609.38306v1, Lemma 4, p. 17

import Mathlib
import Definitions.hex_81.hex_52.Def_WildeQIT_hsNorm
import Definitions.hex_68.hex_27.Def_LeftoverQKD_Divergence

open Matrix
open scoped MatrixOrder ComplexOrder ENNReal

set_option autoImplicit false

namespace LeftoverQKD

/-- **Lemma 4** (arXiv:2609.38306v1, p. 17). For any Hermitian `R` and positive semidefinite `σ`
(possibly singular) on a finite-dimensional space, the Bures seminorm has the variational form
`‖R‖_σ = inf{‖Y‖₂ : R = Re(Y √σ)}`, `Re(W) = ½(W + W†)` (A12); stated for squares in `ℝ≥0∞`:
`‖R‖²_σ = inf{‖Y‖₂² : R = ½(Y√σ + (Y√σ)†)}` (both sides `+∞` when no such `Y` exists). -/
theorem lemma_4 {d : Type} [Fintype d] [DecidableEq d] (R σ : Matrix d d ℂ)
    (hR : R.IsHermitian) (hσ : σ.PosSemidef) :
    buresSq σ R =
      ⨅ (Y : Matrix d d ℂ) (_ : R = (1 / 2 : ℂ) • (Y * CFC.sqrt σ + (Y * CFC.sqrt σ)ᴴ)),
        ENNReal.ofReal (WildeQIT.hsNorm Y ^ 2) := by sorry

end LeftoverQKD

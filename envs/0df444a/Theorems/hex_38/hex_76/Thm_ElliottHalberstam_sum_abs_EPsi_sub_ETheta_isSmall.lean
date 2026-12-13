-- Prove2me | Theorems.hex_38.hex_76.Thm_ElliottHalberstam_sum_abs_EPsi_sub_ETheta_isSmall
-- name    : ElliottHalberstam.sum_abs_EPsi_sub_ETheta_isSmall
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:32:01.621848+00:00
-- url     : https://prove2.me/theorems/387670c7-ec6a-53a8-8574-40fd92e19f87
-- title:
--   For θ < 1 the ψ and ϑ error sums differ by O(x/(log x)^A)
-- statement:
--   Let $\theta < 1$ and $A > 0$. There is $C > 0$ such that for all $x > 2$,
--   $$\sum_{1 \le q \le x^\theta} |E_\psi(x;q) - E_\vartheta(x;q)| \le \frac{C x}{(\log x)^A}.$$
--
--   _Role:_ the analytic content of the equivalence of the $\psi$ and $\vartheta$ forms of $EH(\theta)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/ThetaForm.lean#L338-L433

import Mathlib
import Definitions.hex_c3.hex_af.Def_EH_ThetaForm

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.sum_abs_EPsi_sub_ETheta_isSmall {θ : ℝ} (hθ : θ < 1) {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
      ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, |EPsi x q - ETheta x q| ≤ C * x / Real.log x ^ A := by sorry

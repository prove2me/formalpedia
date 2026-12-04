-- Prove2me | Theorems.hex_18.hex_42.Thm_MindUploadLearning_three_delay_ratio_sharp_bounded_error
-- name    : MindUploadLearning.three_delay_ratio_sharp_bounded_error
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T10:36:38.47989+00:00
-- url     : https://prove2.me/theorems/1842c5ae-3868-55bf-b319-664d414e742d
-- title:
--   Sharp error of a three-delay decay estimate with an unknown baseline
-- statement:
--   Consider three matched synthetic experiments on a learning trace, with equally spaced readout delays. The true responses are $B+A\gamma^i$ at $i=0,1,2$, for an unknown common baseline $B$, amplitude $A>0$, and decay factor $0\le\gamma<1$. Let $Y_i$ be these responses plus errors $e_i$ satisfying $|e_i|\le\varepsilon$. The two noiseless adjacent differences are $d=A(1-\gamma)$ and $\gamma d$. Suppose $d>2\varepsilon\ge0$.
--
--   For the baseline-free estimate $\widehat\gamma=(Y_1-Y_2)/(Y_0-Y_1)$, prove that its absolute error has the exact worst-case value
--   $$\frac{2\varepsilon(1+\gamma)}{d-2\varepsilon}.$$
--   Show it is attained for an admissible triple of additive errors. The formal statement operates on the two differences, so the common baseline is eliminated from the notation.
--
--   This is a bound for a specified estimator in an idealized one-exponential comparison, not a claim that biological eligibility traces always follow that law or a minimax result over all estimators.
-- source:
--   mind-upload.com Research guide, “Six experiments built from the literature,” item 3 (R05–R06) on designing interventions that distinguish candidate rules, https://mind-upload.com/action.html . Exponential eligibility-trace model background: Gerstner et al. (2018), Eq. (1) and §2.3.1, https://doi.org/10.3389/fncir.2018.00053 . The baseline and bounded-error ratio certificate are a synthetic model specialization and not quoted biological results.

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace MindUploadLearning
theorem three_delay_ratio_sharp_bounded_error
    (d γ ε : ℝ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hd : 2 * ε < d) :
    let est : ℝ → ℝ → ℝ → ℝ := fun x y z => (γ * d + y - z) / (d + x - y)
    let M : ℝ := 2 * ε * (1 + γ) / (d - 2 * ε)
    (∀ x y z, |x| ≤ ε → |y| ≤ ε → |z| ≤ ε → |est x y z - γ| ≤ M) ∧
      |est (-ε) ε (-ε) - γ| = M := by sorry
end MindUploadLearning

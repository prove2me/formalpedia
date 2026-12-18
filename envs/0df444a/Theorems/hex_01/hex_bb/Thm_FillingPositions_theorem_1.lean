-- Prove2me | Theorems.hex_01.hex_bb.Thm_FillingPositions_theorem_1
-- name    : FillingPositions.theorem_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:25:44.946671+00:00
-- url     : https://prove2.me/theorems/01bbf2cc-080d-5da3-a699-16b94546e3e7
-- title:
--   Theorem 1 — under convex 1/F every feasible mechanism has a feasible common lottery with the same accepted masses; an optimal common lottery exists
-- statement:
--   Suppose $1/F$ is convex on $\Theta$. (a) For every agent mass $D>0$ and every feasible direct mechanism $a$ there is a feasible common lottery $\tilde a$ with $s(\tilde a)=s(a)$. (b) Consequently, for every upper semicontinuous objective $V:\mathbb R^N_+\to\mathbb R$ and every $D>0$, an optimal mechanism exists and some optimal mechanism is a common lottery.
--
--   Differences from the source:
--   - encoding: types and positions on the grid {0, 1/(N−1), …, 1}, lotteries in Δ(X ∪ {∅}) → indices Fin N with 2 ≤ N, a i k = a(x_k; θ_i), sub-probability vectors (nonnegative, total ≤ 1); reason: Lean convention; every instance of the model is covered
--   - reading: any designer objective V → every V upper semicontinuous on ℝ^N_+; reason: the paper's standing assumption on V (p. 7, fn 23); no monotonicity is assumed
-- source:
--   Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Theorem 1, p. 14

import Mathlib
import Definitions.hex_da.hex_4f.Def_FillingPositions_Model
import Definitions.hex_11.hex_12.Def_FillingPositions_GridConvexity

namespace FillingPositions

/-- **Theorem 1** (Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Theorem 1, p. 14). Suppose `1/F` is convex on `Θ`. For any feasible
direct mechanism `a` there is a feasible common lottery `ã` with `s(a) = s(ã)`. In particular, for
any designer objective `V` and agent mass `D` there is an optimal mechanism that is a common
lottery.

**Formalization Note.** Clause (a) holds for every agent mass `D > 0` and every capacity pmf `g`;
clause (b) quantifies over every upper semicontinuous `V : ℝ^N_+ → ℝ` (the paper's standing
assumption on `V`, p. 7; no monotonicity) and every `D > 0`, and asserts existence of an optimal
mechanism together with its common-lottery form. Convexity is the three-point definition on the
grid `Θ` (p. 13). -/
theorem theorem_1 {N : ℕ} (hN : 2 ≤ N) (f g : Fin N → ℝ) (hf : IsFullSupportPMF f) (hg : IsPMF g)
    (hconv : ConvexOnGrid (gridPt N) (fun i => 1 / cdf f i)) :
    (∀ D : ℝ, 0 < D → ∀ a : Mechanism N, IsFeasible f g D a →
      ∃ a' : Mechanism N, IsFeasible f g D a' ∧ IsCommonLottery a' ∧
        acceptedMass f D a' = acceptedMass f D a) ∧
    (∀ V : (Fin N → ℝ) → ℝ, UpperSemicontinuousOn V (nonnegOrthant N) → ∀ D : ℝ, 0 < D →
      ∃ a : Mechanism N, IsOptimal V f g D a ∧ IsCommonLottery a) := by sorry

end FillingPositions

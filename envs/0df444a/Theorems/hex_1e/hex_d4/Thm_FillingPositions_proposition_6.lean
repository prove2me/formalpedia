-- Prove2me | Theorems.hex_1e.hex_d4.Thm_FillingPositions_proposition_6
-- name    : FillingPositions.proposition_6
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:28:32.169394+00:00
-- url     : https://prove2.me/theorems/1ed4bfc3-19f9-51d0-b161-81604ac3c850
-- title:
--   Proposition 6 — Theorem 1 on an unevenly spaced utility grid
-- statement:
--   In the model of Section 5 with $\Gamma=\{\gamma_0\}$, suppose $1/H(u^{-1}(\cdot;\gamma_0))$ is convex on $u(Q;\gamma_0)$ (every outside-option quality having positive probability and $g$ a pmf). (a) For every $D>0$ and every feasible direct mechanism $a$ there is a feasible common lottery $\tilde a$ with $s(\tilde a)=s(a)$. (b) For every upper semicontinuous $V$ and every $D>0$ there is an optimal mechanism that is a common lottery.
--
--   Differences from the source:
--   - encoding: Γ = {γ_0}, qualities q_0 < … < q_{N−1}, u(·; γ_0) strictly increasing, 1/H(u^{−1}(·; γ_0)) convex on u(Q; γ_0) → [Unique Γ]; u γ k = u(q_k; γ) with StrictMono (u γ); ConvexOnGrid (u default) (k ↦ 1/H(q_k)); b i γ k = a(q_k; q_i, γ); reason: Lean convention; only the utilities at Q enter the model
--   - reading: the baseline's full-support assumption on the type distribution → every outside-option quality has positive probability, h_Q(q_i) > 0; reason: fn 34: the constraints are 'analogous to those in our baseline model', where f has full support; it makes 1/H defined
--   - reading: any designer objective V → every V upper semicontinuous on ℝ^N_+; reason: the paper's standing assumption on V (p. 7, fn 23); no monotonicity is assumed
-- source:
--   Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Proposition 6, p. 23

import Mathlib
import Definitions.hex_da.hex_4f.Def_FillingPositions_Model
import Definitions.hex_0d.hex_10.Def_FillingPositions_Ordinal
import Definitions.hex_11.hex_12.Def_FillingPositions_GridConvexity

namespace FillingPositions

/-- **Proposition 6** (Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Proposition 6, p. 23). Suppose `Γ = {γ_0}` and
`1/H(u^{−1}(·; γ_0))` is convex on `u(Q; γ_0)`. For any feasible direct mechanism `a` there is a
feasible common lottery `ã` with `s(a) = s(ã)`. In particular, for any designer objective `V` and
agent mass `D`, there is an optimal mechanism that is a common lottery.

**Formalization Note.**
* `Γ = {γ_0}` is `[Unique Γ]` (`γ_0 = default`); `u γ k = u(q_k; γ)` with `u(·; γ)` strictly
  increasing, so the utility grid `u(Q; γ_0)` may be unevenly spaced and need not contain `0` or
  `1`.
* Convexity of `1/H(u^{−1}(·; γ_0))` on `u(Q; γ_0)` is the three-point definition on that finite
  set: `ConvexOnGrid (u γ_0) (k ↦ 1/H(q_k))`.
* The baseline's full support carries over (fn 34: constraints "analogous to those in our
  baseline model"): every outside-option quality has positive probability, `h_Q(q_i) > 0`, so
  `1/H` is defined. `g` is a pmf on `Q`; `V` is upper semicontinuous on `ℝ^N_+`; `D > 0`.
* Both clauses are stated, as in Theorem 1. -/
theorem proposition_6 {N : ℕ} {Γ : Type*} [Fintype Γ] [Unique Γ] (u : Γ → Fin N → ℝ)
    (hu : ∀ γ, StrictMono (u γ)) (h : Fin N → Γ → ℝ) (hh : IsJointPMF h)
    (hfull : ∀ i, 0 < outsideMarginal h i) (g : Fin N → ℝ) (hg : IsPMF g)
    (hconv : ConvexOnGrid (u default) (fun k => 1 / outsideCdf h k)) :
    (∀ D : ℝ, 0 < D → ∀ b : OrdMechanism N Γ, IsFeasibleOrd u h g D b →
      ∃ b' : OrdMechanism N Γ, IsFeasibleOrd u h g D b' ∧ IsCommonLotteryOrd b' ∧
        acceptedMassOrd h D b' = acceptedMassOrd h D b) ∧
    (∀ V : (Fin N → ℝ) → ℝ, UpperSemicontinuousOn V (nonnegOrthant N) → ∀ D : ℝ, 0 < D →
      ∃ b : OrdMechanism N Γ, IsOptimalOrd V u h g D b ∧ IsCommonLotteryOrd b) := by sorry

end FillingPositions

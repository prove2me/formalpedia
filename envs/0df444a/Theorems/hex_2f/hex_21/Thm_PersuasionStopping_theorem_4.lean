-- Prove2me | Theorems.hex_2f.hex_21.Thm_PersuasionStopping_theorem_4
-- name    : PersuasionStopping.theorem_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:30.408194+00:00
-- url     : https://prove2.me/theorems/2f21dbba-be07-5e46-b43b-c471a36c1d4a
-- title:
--   Theorem 4 — time-risk averse: t̄ ≤ max{J̄_V⁻¹∘J̲_V(t̲), J̄_U⁻¹∘J̲_U(t̲)} for regular solutions with t̲ > 0
-- statement:
--   Let $T=[0,\bar T]$ and $U,V$ be twice differentiable in $t$ with $V''_t<0$ and $U''_t<0$ at every $(\mu,t)$. If regular $f,\Lambda$ (Definition 1) solve (D) and $\underline t=\inf_t\operatorname{supp}(f)>0$, then
--   $$\bar t\le\max\{\bar J_V^{-1}(\underline J_V(\underline t)),\ \bar J_U^{-1}(\underline J_U(\underline t))\},$$
--   where $\bar J_W(t)=\max_\mu W'_t(\mu,t)$, $\underline J_W(t)=\min_\mu W'_t(\mu,t)$ and $\bar J_W^{-1}(y)=\sup\{s\in T:\bar J_W(s)\ge y\}$.
--
--   Differences from the source:
--   - generalization: J̄⁻¹ the inverse correspondence, "the max is taken over the image of the correspondences" → J̄⁻¹(y) = sup{s ∈ T : J̄(s) ≥ y}; reason: J̄ is nonincreasing under strict time-concavity, so whenever the printed preimage {s : J̄(s) = y} is nonempty its largest point is this supremum; the Lean bound also covers the case where that preimage is empty and the printed max is undefined
--   - reading: max_μ / min_μ in J̄, J̲ → supremum / infimum over Δ(Θ) in EReal; reason: they coincide with max/min whenever attained
--   - reading: V″_t, U″_t, V′_t sign conditions → at every (μ,t) ∈ Δ(Θ) × T, with U1, U2, V1, V2 the first and second derivatives of U(μ,·), V(μ,·) within T (one-sided at the ends); reason: §4: "U, V are twice differentiable in t" (p. 14)
--   - reading: "f, Λ solve (D)" → SolvesD f Λ: f attains sup_f inf_Λ L and Λ attains inf_Λ sup_f L; reason: the meaning in Lemma 1 (p. 7)
--   - reading: the theorem does not repeat Assumptions 1 and 2 → Assumptions 1 and 2 are hypotheses; reason: maintained "for the remainder of the paper" (p. 7); they make (D) solvable
--   - reading: compact time space T, "a continuous interval throughout the body" → T = [0, Tbar] with Tbar > 0; reason: the body's convention (Section 4 writes T = [0, T̄]); the continuum is kept, finite T is not used
--   - encoding: U and V indirect utilities (no measurability stated) → U and V Borel measurable (Model.Standing); reason: makes ∫ V df and ∫ U df Lebesgue integrals; excludes no case in which the paper's integrals are defined
-- source:
--   A. Koh, S. Sanguanmoo, W. Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, Theorem 4, pp. 15-16

import Mathlib
import Definitions.hex_ab.hex_db.Def_PersuasionStopping_TimeRisk

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PersuasionStopping

/-- **Theorem 4** (Time-risk averse; arXiv:2406.12278v4, Theorem 4, pp. 15-16). Let `T = [0, Tbar]`
and `U, V` be twice differentiable in `t` (§4, p. 14), with first and second time derivatives
`U1, U2, V1, V2`. Suppose `V''_t < 0`, `U''_t < 0`, and regular `f` and `Λ` (Definition 1) solve (D)
with `t̲ = inf_t supp(f) > 0`. Then
`t̄ ≤ max{J̄_V⁻¹ ∘ J̲_V(t̲), J̄_U⁻¹ ∘ J̲_U(t̲)}`, where `J̄_W(t) = max_μ W'_t(μ, t)`,
`J̲_W(t) = min_μ W'_t(μ, t)` and `J̄_W⁻¹(y) = sup{s ∈ T : J̄_W(s) ≥ y}`. -/
theorem theorem_4 {Θ : Type} [Fintype Θ] [DecidableEq Θ] (M : Model Θ) (hM : M.Standing)
    (h1 : M.Assumption1) (h2 : M.Assumption2) (U1 U2 V1 V2 : (Θ → ℝ) → ℝ → ℝ)
    (hU : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T,
      HasDerivWithinAt (M.U μ) (U1 μ t) M.T t ∧ HasDerivWithinAt (U1 μ) (U2 μ t) M.T t)
    (hV : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T,
      HasDerivWithinAt (M.V μ) (V1 μ t) M.T t ∧ HasDerivWithinAt (V1 μ) (V2 μ t) M.T t)
    (hcurv : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T, V2 μ t < 0 ∧ U2 μ t < 0)
    (f : Measure ((Θ → ℝ) × ℝ)) (Λ : Measure ℝ) (hD : M.SolvesD f Λ) (hreg : Model.IsRegular f Λ)
    (htlow : 0 < Model.infTime f) :
    Model.supTime f ≤ max (M.JsupInv V1 (Model.Jinf V1 (Model.infTime f)))
      (M.JsupInv U1 (Model.Jinf U1 (Model.infTime f))) := by sorry

end PersuasionStopping

-- Prove2me | Theorems.hex_1a.hex_78.Thm_JHolomorphic_HasWeakPartialsOn_smul_left_of_lipschitzWith
-- name    : JHolomorphic.HasWeakPartialsOn.smul_left_of_lipschitzWith
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-27T10:28:29.450765+00:00
-- url     : https://prove2.me/theorems/1a782427-0fd5-52fc-9981-4ab252f17c83
-- title:
--   Product rule for weak partial derivatives with a Lipschitz real factor
-- statement:
--   Let $U\subseteq\mathbb{C}$ be open and let $w:\mathbb{C}\to E$ (a finite-dimensional real normed space) have weak partial derivatives $w_s, w_t$ on $U$, with $w, w_s, w_t$ integrable on every compact subset of $U$. Let $\beta:\mathbb{C}\to\mathbb{R}$ be globally Lipschitz. Then $\beta w$ has weak partial derivatives
--   $$(\partial_s\beta)\,w+\beta\,w_s,\qquad (\partial_t\beta)\,w+\beta\,w_t$$
--   on $U$, where $\partial_s\beta(z)=D\beta(z)\,1$ and $\partial_t\beta(z)=D\beta(z)\,i$ are the pointwise partial derivatives.
--
--   This is the counterpart of the weak product rule `JHolomorphic.HasWeakPartialsOn.smul_left` for factors that are only Lipschitz rather than $C^1$, such as maps reflected across a boundary curve.
--
--   **Formalization Note** The pointwise partials are `fderiv ℝ β z 1` and `fderiv ℝ β z Complex.I`, with Mathlib's convention that `fderiv` is `0` where `β` is not differentiable. The weak partials are in the sense of `HasWeakPartialsOn U`, tested against real `C^∞` functions with compact support in `U`.
-- source:
--   Standard (Sobolev spaces); see L. C. Evans, R. F. Gariepy, Measure Theory and Fine Properties of Functions, Section 4.2 and Theorem 6.2.1; Lipschitz counterpart of JHolomorphic.HasWeakPartialsOn.smul_left

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory Metric
open scoped NNReal

/-- Product rule for weak partial derivatives with a real globally Lipschitz factor: if `w` has
weak partials `wₛ`, `wₜ` on the open set `U`, all integrable on compact subsets of `U`, and
`β : ℂ → ℝ` is Lipschitz, then `β • w` has weak partials `(∂ₛβ) w + β wₛ` and `(∂ₜβ) w + β wₜ`
on `U`, where `∂ₛβ z = fderiv ℝ β z 1` and `∂ₜβ z = fderiv ℝ β z i`. -/
theorem HasWeakPartialsOn.smul_left_of_lipschitzWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : Set ℂ} (hU : IsOpen U) {β : ℂ → ℝ}
    {K : ℝ≥0} (hβ : LipschitzWith K β) {w ws wt : ℂ → E} (hw : HasWeakPartialsOn U w ws wt)
    (hint : ∀ K ⊆ U, IsCompact K →
      IntegrableOn w K ∧ IntegrableOn ws K ∧ IntegrableOn wt K) :
    HasWeakPartialsOn U (fun z => β z • w z) (fun z => fderiv ℝ β z 1 • w z + β z • ws z)
      (fun z => fderiv ℝ β z Complex.I • w z + β z • wt z) := by
  sorry

end JHolomorphic

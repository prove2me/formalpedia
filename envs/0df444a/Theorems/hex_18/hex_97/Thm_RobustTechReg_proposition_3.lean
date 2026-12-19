-- Prove2me | Theorems.hex_18.hex_97.Thm_RobustTechReg_proposition_3
-- name    : RobustTechReg.proposition_3
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:32.781019+00:00
-- url     : https://prove2.me/theorems/1897fdd7-4d3f-5e39-b12b-08010aab6cd7
-- title:
--   Proposition 3 — a convex-transform increase in risk appetite worsens the worst case
-- statement:
--   **Proposition 3.** Under no principal learning, with $U\in\mathcal U$ known, fix mechanisms $\varphi,\varphi'$ with $U_{\varphi'}(\theta,l)=g(U_\varphi(\theta,l))$ for all $\theta,l$ and some increasing convex $g:\mathbb R\to\mathbb R$. Then $\inf_{\mathcal F}E[V(\mu_{\ell^*},\ell^*(\varphi,\mathcal F,U))]\ge\inf_{\mathcal F}E[V(\mu_{\ell^*},\ell^*(\varphi',\mathcal F,U))]$.
--
--   Differences from the source:
--   - reading: the probability space Ω is abstract but "sufficiently rich" (Appendix A.1) → Setting.rich: a uniform random variable independent of θ and of the principal's information G_L; reason: the constructions of agent learning processes in the proofs (e.g. Lemmas 3–5, Theorem 2) need extra randomness; an independent uniform variable generates every such extension
--   - encoding: the right-continuous posterior martingale µ_l = E[θ|F_l] evaluated at a stopping level ℓ → belief = E[θ | F_ℓ] for the stopped σ-algebra F_ℓ; reason: optional sampling for the right-continuous posterior martingale; the two agree a.s.
--   - reading: expectations E[U(µ_ℓ,ℓ) − φ_ℓ] of extended-real payoffs (not defined in the paper) → E[X⁺] − E[X⁻] if E[X⁻] < ∞, and −∞ otherwise; reason: a level prohibited by a +∞ tax with positive probability gives the agent −∞
--   - encoding: ℓ*(φ,F,U), the largest solution of (O), exists (Online Appendix VI.1) → a choice of the a.s.-unique largest solution; payoff 0 (no development) if none exists; reason: the fallback is never used when the existence claim of Online Appendix VI.1 holds
--   - reading: "increasing convex g" (Assumption 1) → strictly increasing convex g; reason: "increasing" read as strictly increasing; the constructed preferences of the proofs (U = εV, piecewise-linear g) are strictly increasing, and l*_{g∘V}(1) = L needs it
--   - reading: the agent first decides whether to participate (§2.5) → the payoff E[V(µ_ℓ*, ℓ*(φ,F,U))] at the largest solution of (O), as displayed in (L), (D) and the dominance criterion; reason: the displayed objectives contain no participation stage; it enters only the revenue extension (Proposition 6)
--   - reading: conditions (i)–(ii) on the state laws P_θ of the principal's signal → imposed when 0 < µ_{0−} < 1, with (ii) for levels l' > l of L in place of l + ε and log Λ < −M written Λ < e^{−M}; reason: P_θ = P(·|θ) is determined by P only when both states have positive probability; for a discrete L the later levels play the role of l + ε
--   - encoding: U_φ'(θ,l) = g ∘ U_φ(θ,l) with g : ℝ → ℝ → both mechanisms finite at every level and the identity for the real values u − φ; reason: g(U_φ) is defined only for real U_φ
--   - reading: §4 setting → no principal learning; reason: Proposition 3 is stated in §4, which focuses on no principal learning
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Proposition 3, p. 38

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_d3.hex_47.Def_RobustTechReg_InducesWeakOptimism

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Proposition 3** (arXiv:2408.17398v2, Proposition 3, p. 38). Under no principal learning, fix a
known `U ∈ 𝓤` and two mechanisms `φ, φ'` such that `U_{φ'}(θ,l) = g(U_φ(θ,l))` for every `θ ∈ Θ`,
`l ∈ L` and some increasing convex `g : ℝ → ℝ`. Then
`inf_{F ∈ 𝓕} E[V(µ_{ℓ*}, ℓ*(φ,F,U))] ≥ inf_{F ∈ 𝓕} E[V(µ_{ℓ*}, ℓ*(φ',F,U))]`.

**Formalization Note** `U_φ(θ,l) = u(θ,l) − φ_l` must be real for `g(U_φ)` to make sense, so both
mechanisms take finite values. -/
theorem proposition_3 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (hS : NoPrincipalLearning S) (u : StatePayoff)
    (hu : u ∈ AgentPrefs M.v) (φ φ' : L.Lvl → Ω → EReal) (hφ : InPhi S φ) (hφ' : InPhi S φ')
    (hfin : ∀ l ω, φ l ω ≠ ⊤ ∧ φ l ω ≠ ⊥) (hfin' : ∀ l ω, φ' l ω ≠ ⊤ ∧ φ' l ω ≠ ⊥)
    (g : ℝ → ℝ) (hg : StrictMono g) (hgc : ConvexOn ℝ Set.univ g)
    (hrel : ∀ (l : L.Lvl) (ω : Ω),
      u.good l - (φ' l ω).toReal = g (u.good l - (φ l ω).toReal) ∧
        u.bad l - (φ' l ω).toReal = g (u.bad l - (φ l ω).toReal)) :
    worstL S u φ' ≤ worstL S u φ := by sorry

end RobustTechReg

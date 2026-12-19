-- Prove2me | Theorems.hex_32.hex_0d.Thm_RobustTechReg_proposition_8
-- name    : RobustTechReg.proposition_8
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:30.204127+00:00
-- url     : https://prove2.me/theorems/320d5bc9-0169-5a16-b9e0-b8c82d871360
-- title:
--   Proposition 8 — the worst case under the best undominated stopping rule equals that under $\ell^*$ (corrected: $\ell^*(\varphi,\mu,U)$ read as $\ell^*(\varphi,\mathcal F,U)$)
-- statement:
--   **Proposition 8.** Under no principal learning, for any mechanism $\varphi$ with $U_\varphi=g\circ V$ for some convex $g$: $\inf_{\mathcal F}\sup_{\ell\in\mathrm{USR}[U_\varphi,\mathcal F]}E[V(\mu_\ell,\ell)]=\inf_{\mathcal F}E[V(\mu_{\ell^*},\ell^*(\varphi,\mathcal F,U))]$.
--
--   Differences from the source:
--   - reading: the probability space Ω is abstract but "sufficiently rich" (Appendix A.1) → Setting.rich: a uniform random variable independent of θ and of the principal's information G_L; reason: the constructions of agent learning processes in the proofs (e.g. Lemmas 3–5, Theorem 2) need extra randomness; an independent uniform variable generates every such extension
--   - encoding: the right-continuous posterior martingale µ_l = E[θ|F_l] evaluated at a stopping level ℓ → belief = E[θ | F_ℓ] for the stopped σ-algebra F_ℓ; reason: optional sampling for the right-continuous posterior martingale; the two agree a.s.
--   - reading: expectations E[U(µ_ℓ,ℓ) − φ_ℓ] of extended-real payoffs (not defined in the paper) → E[X⁺] − E[X⁻] if E[X⁻] < ∞, and −∞ otherwise; reason: a level prohibited by a +∞ tax with positive probability gives the agent −∞
--   - encoding: ℓ*(φ,F,U), the largest solution of (O), exists (Online Appendix VI.1) → a choice of the a.s.-unique largest solution; payoff 0 (no development) if none exists; reason: the fallback is never used when the existence claim of Online Appendix VI.1 holds
--   - reading: "increasing convex g" (Assumption 1) → strictly increasing convex g; reason: "increasing" read as strictly increasing; the constructed preferences of the proofs (U = εV, piecewise-linear g) are strictly increasing, and l*_{g∘V}(1) = L needs it
--   - reading: the agent first decides whether to participate (§2.5) → the payoff E[V(µ_ℓ*, ℓ*(φ,F,U))] at the largest solution of (O), as displayed in (L), (D) and the dominance criterion; reason: the displayed objectives contain no participation stage; it enters only the revenue extension (Proposition 6)
--   - reading: conditions (i)–(ii) on the state laws P_θ of the principal's signal → imposed when 0 < µ_{0−} < 1, with (ii) for levels l' > l of L in place of l + ε and log Λ < −M written Λ < e^{−M}; reason: P_θ = P(·|θ) is determined by P only when both states have positive probability; for a discrete L the later levels play the role of l + ε
--   - correction: the right-hand side prints ℓ*(φ, µ, U) → ℓ*(φ, F, U); reason: as in Proposition 4: ℓ*'s second argument is the learning process and the infimum is over F
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Online Appendix, Proposition 8, p. 22

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_d3.hex_47.Def_RobustTechReg_InducesWeakOptimism
import Definitions.hex_1c.hex_cd.Def_RobustTechReg_SolvesDAdv

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Proposition 8 (Worst-case under undominated stopping rules)** (arXiv:2408.17398v2, Online Appendix
Proposition 8, p. OA-22). Under no principal learning, for any mechanism `φ` with `U_φ = g ∘ V` for
some convex `g`:
`inf_{F ∈ 𝓕} sup_{ℓ ∈ USR[U_φ,F]} E[V(µ_ℓ,ℓ)] = inf_{F ∈ 𝓕} E[V(µ_{ℓ*}, ℓ*(φ,F,U))]`.

**Formalization Note** The right-hand side prints `ℓ*(φ, µ, U)`; `ℓ*` takes the learning process as its
second argument (p. 13), and the infimum is over `F`, so it is read `ℓ*(φ, F, U)`. -/
theorem proposition_8 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (hS : NoPrincipalLearning S) (u : StatePayoff)
    (hu : u ∈ AgentPrefs M.v) (φ : L.Lvl → Ω → EReal) (hφ : InPhi S φ) (g : ℝ → ℝ)
    (hgc : ConvexOn ℝ Set.univ g)
    (hrel : ∀ (l : L.Lvl) (ω : Ω), ((u.good l : ℝ) : EReal) - φ l ω = ((g (M.v.good l) : ℝ) : EReal) ∧
      ((u.bad l : ℝ) : EReal) - φ l ω = ((g (M.v.bad l) : ℝ) : EReal)) :
    (⨅ F : Learning S, ⨆ ℓ ∈ {ℓ | IsUndominatedStop S F u φ ℓ}, ((payVal M F.F M.v ℓ : ℝ) : EReal)) =
      worstL S u φ := by sorry

end RobustTechReg

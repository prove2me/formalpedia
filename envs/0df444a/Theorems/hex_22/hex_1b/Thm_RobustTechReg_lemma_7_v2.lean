-- Prove2me | Theorems.hex_22.hex_1b.Thm_RobustTechReg_lemma_7_v2
-- name    : RobustTechReg.lemma_7_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:10:34.319696+00:00
-- url     : https://prove2.me/theorems/221bd312-ae02-561a-becd-1e793b459ccf
-- title:
--   Lemma 7 — limit with option suffices for dual robustness
-- statement:
--   **Lemma 7.** If $\varphi\in\Phi$ is a limit with option mechanism induced by $\bar\ell$ (the two conditions of Proposition 1), and if the level $\bar\ell$ is itself not prohibited ($\varphi_{\bar\ell}<+\infty$ almost surely), then $\varphi$ is dually-robust. Here $\Phi$ is the set of adaptive mechanisms (conditions (i)–(iii) of §2.4, progressively measurable) for which the agent's problem (O) has a largest solution $\ell^*(\varphi,\mathcal F,U)$ for every $(\mathcal F,U)\in\mathfrak F\times\mathcal U$, and (L), (D) and dominance are taken over this $\Phi$.
--
--   Differences from the source:
--   - reading: the probability space Ω is abstract but "sufficiently rich" (Appendix A.1) → Setting.rich: a uniform random variable independent of θ and of the principal's information G_L; reason: the constructions of agent learning processes in the proofs (e.g. Lemmas 3–5, Theorem 2) need extra randomness; an independent uniform variable generates every such extension
--   - encoding: the right-continuous posterior martingale µ_l = E[θ|F_l] evaluated at a stopping level ℓ → belief = E[θ | F_ℓ] for the stopped σ-algebra F_ℓ; reason: optional sampling for the right-continuous posterior martingale; the two agree a.s.
--   - reading: expectations E[U(µ_ℓ,ℓ) − φ_ℓ] of extended-real payoffs (not defined in the paper) → E[X⁺] − E[X⁻] if E[X⁻] < ∞, and −∞ otherwise; reason: a level prohibited by a +∞ tax with positive probability gives the agent −∞
--   - correction: Φ is the set of processes satisfying (i)–(iii) of §2.4, and ℓ*(φ,F,U) exists for every φ ∈ Φ (footnote 26, Online Appendix VI.1) → Φ is the set of progressively measurable processes satisfying (i)–(iii) for which the agent's problem (O) has a largest solution for every (F,U) (InPhi_v2); reason: the existence claim fails for some processes satisfying (i)–(iii), e.g. an infinite subsidy at a level that is not the last non-prohibited one, where every stopping level reaching it with positive probability is optimal; for mechanisms in the restricted class the largest solution is the one the paper refers to, and the convention used for the remaining mechanisms (payoff 0) no longer enters the statement
--   - reading: "increasing convex g" (Assumption 1) → strictly increasing convex g; reason: "increasing" read as strictly increasing; the constructed preferences of the proofs (U = εV, piecewise-linear g) are strictly increasing, and l*_{g∘V}(1) = L needs it
--   - reading: the agent first decides whether to participate (§2.5) → the payoff E[V(µ_ℓ*, ℓ*(φ,F,U))] at the largest solution of (O), as displayed in (L), (D) and the dominance criterion; reason: the displayed objectives contain no participation stage; it enters only the revenue extension (Proposition 6)
--   - reading: conditions (i)–(ii) on the state laws P_θ of the principal's signal → imposed when 0 < µ_{0−} < 1, with (ii) for levels l' > l of L in place of l + ε and log Λ < −M written Λ < e^{−M}; reason: P_θ = P(·|θ) is determined by P only when both states have positive probability; for a discrete L the later levels play the role of l + ε
--   - correction: a limit with option mechanism φ ∈ Φ is dually-robust → additionally φ_ℓ̄ < +∞ almost surely; reason: the two conditions of Proposition 1 hold vacuously for φ ≡ +∞ (the option condition reads +∞ ≥ +∞), under which every stopping level gives the agent −∞, all of them are optimal, and the largest one is the top level L; the proof of Lemma 7 uses that stopping at ℓ̄ is feasible for the agent. Excluded: mechanisms that prohibit ℓ̄ itself with positive probability
--
--   **Formalization Note.** This statement supersedes `RobustTechReg.lemma_7`, which was disproved by the mechanism $\varphi\equiv+\infty$ in a model where the direct-experimentation value is negative (there (O) had no largest solution in the old sense for some preferences, or selected the top level).
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Lemma 7, p. 62

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Lemma 7** (arXiv:2408.17398v2, Lemma 7, p. 62). If `φ ∈ Φ` satisfies the two conditions of
Proposition 1 (limit and option at `ℓ̄`), then `φ` is dually-robust.

**Formalization Note** `Φ` is the class `InPhi_v2` (conditions (i)–(iii) of §2.4, progressive
measurability, and existence of the largest solution of (O) for every `(F, U)`), and the level
`ℓ̄` itself is not prohibited: `φ_ℓ̄ < +∞` almost surely. Without the latter the mechanism
`φ ≡ +∞` satisfies both conditions vacuously while every stopping level is then optimal for the
agent. This supersedes `RobustTechReg.lemma_7`. -/
theorem lemma_7_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (φ : L.Lvl → Ω → EReal) (hφ : InPhi_v2 S φ) (hlwo : IsLimitWithOption S φ ℓbar)
    (hfin : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω < ⊤) :
    SolvesD_v2 S φ := by sorry

end RobustTechReg

-- Prove2me | Theorems.hex_0d.hex_37.Thm_RobustTechReg_lemma_13
-- name    : RobustTechReg.lemma_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:49:54.069705+00:00
-- url     : https://prove2.me/theorems/0d37b76b-9e4b-5354-b6ec-170179268a05
-- title:
--   Lemma 13 — meet and join of solutions of (OSP-$\varepsilon_1$), (OSP-$\varepsilon_2$)
-- statement:
--   **Lemma 13.** Let $\varepsilon_1>\varepsilon_2>0$ and let $\eta_{\varepsilon_1},\eta_{\varepsilon_2}$ solve (OSP-$\varepsilon_1$) and (OSP-$\varepsilon_2$). Then $\eta_{\varepsilon_1}\wedge\eta_{\varepsilon_2}$ solves (OSP-$\varepsilon_1$) and $\eta_{\varepsilon_1}\vee\eta_{\varepsilon_2}$ solves (OSP-$\varepsilon_2$).
--
--   Differences from the source:
--   - reading: the probability space Ω is abstract but "sufficiently rich" (Appendix A.1) → Setting.rich: a uniform random variable independent of θ and of the principal's information G_L; reason: the constructions of agent learning processes in the proofs (e.g. Lemmas 3–5, Theorem 2) need extra randomness; an independent uniform variable generates every such extension
--   - encoding: the right-continuous posterior martingale µ_l = E[θ|F_l] evaluated at a stopping level ℓ → belief = E[θ | F_ℓ] for the stopped σ-algebra F_ℓ; reason: optional sampling for the right-continuous posterior martingale; the two agree a.s.
--   - reading: expectations E[U(µ_ℓ,ℓ) − φ_ℓ] of extended-real payoffs (not defined in the paper) → E[X⁺] − E[X⁻] if E[X⁻] < ∞, and −∞ otherwise; reason: a level prohibited by a +∞ tax with positive probability gives the agent −∞
--   - encoding: ℓ*(φ,F,U), the largest solution of (O), exists (Online Appendix VI.1) → a choice of the a.s.-unique largest solution; payoff 0 (no development) if none exists; reason: the fallback is never used when the existence claim of Online Appendix VI.1 holds
--   - reading: "increasing convex g" (Assumption 1) → strictly increasing convex g; reason: "increasing" read as strictly increasing; the constructed preferences of the proofs (U = εV, piecewise-linear g) are strictly increasing, and l*_{g∘V}(1) = L needs it
--   - reading: the agent first decides whether to participate (§2.5) → the payoff E[V(µ_ℓ*, ℓ*(φ,F,U))] at the largest solution of (O), as displayed in (L), (D) and the dominance criterion; reason: the displayed objectives contain no participation stage; it enters only the revenue extension (Proposition 6)
--   - reading: conditions (i)–(ii) on the state laws P_θ of the principal's signal → imposed when 0 < µ_{0−} < 1, with (ii) for levels l' > l of L in place of l + ε and log Λ < −M written Λ < e^{−M}; reason: P_θ = P(·|θ) is determined by P only when both states have positive probability; for a discrete L the later levels play the role of l + ε
--   - generalization: A₁* = {φ_ℓ₀ < φ_ℓ̄} ∩ {θ = 1} from the proof of Lemma 5 → any measurable event A₁ ⊆ {θ = 1} and any G-stopping level ℓ₀; reason: the proof uses only A₁ ⊆ {θ = 1} and that V(1,·) is increasing; the event of Lemma 5 is a special case
--   - reading: the two constructed levels are both printed η* → the pointwise minimum and maximum; reason: the lemma's meet and join
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Online Appendix, Lemma 13, p. 1

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_94.hex_ac.Def_RobustTechReg_SolvesOSP

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Lemma 13** (arXiv:2408.17398v2, Online Appendix Lemma 13, p. OA-1). Let `ε₁ > ε₂ > 0`, and let
`η_{ε₁}` and `η_{ε₂}` solve (OSP-`ε₁`) and (OSP-`ε₂`). Then `η_{ε₁} ∧ η_{ε₂}` solves (OSP-`ε₁`) and
`η_{ε₁} ∨ η_{ε₂}` solves (OSP-`ε₂`).

**Formalization Note** (OSP-`ε`) maximizes `E[V(θ,s)·1{Z^ε = 0}] = E[V(θ,s)] − ε·E[V(θ,s)·1_{A₁}]`
over `G`-stopping levels `s ≥ ℓ₀` (`ospObj`). The event `A₁` is any measurable event on which the
technology is beneficial (in the proof of Lemma 5, `A₁* = {φ_{ℓ₀} < φ_{ℓ̄}} ∩ {θ = 1}`). The two
constructed levels (both printed `η*`) are the pointwise minimum and maximum. -/
theorem lemma_13 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (A : Set Ω) (hA : MeasurableSet A)
    (hAθ : A ⊆ {ω | M.θ ω = 1}) (ℓ₀ : Ω → L.Lvl) (hℓ₀ : IsStopLevel S.G ℓ₀) (ε₁ ε₂ : ℝ)
    (hε₂ : 0 < ε₂) (hε : ε₂ < ε₁) (η₁ η₂ : Ω → L.Lvl) (hη₁ : SolvesOSP S A ε₁ ℓ₀ η₁)
    (hη₂ : SolvesOSP S A ε₂ ℓ₀ η₂) :
    SolvesOSP S A ε₁ ℓ₀ (fun ω => min (η₁ ω) (η₂ ω)) ∧
      SolvesOSP S A ε₂ ℓ₀ (fun ω => max (η₁ ω) (η₂ ω)) := by sorry

end RobustTechReg

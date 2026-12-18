-- Prove2me | Theorems.hex_24.hex_ad.Thm_RobustTechReg_theorem_3
-- name    : RobustTechReg.theorem_3
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:42.671925+00:00
-- url     : https://prove2.me/theorems/24ad4d2b-bc98-565c-acd3-70f4c278d165
-- title:
--   Theorem 3 (Time-consistency) — $\varphi^*$ is time-consistent; on a finite $\mathcal L$ it is the only time-consistent dually-robust mechanism
-- statement:
--   **Theorem 3 (Time-consistency).** The adaptive sandbox $\varphi^*$ is time-consistent. If the technology space $\mathcal L$ is finite, then $\varphi^*$ is the only time-consistent and dually-robust mechanism: every time-consistent dually-robust mechanism is equivalent to $\varphi^*$.
--
--   Differences from the source:
--   - reading: the probability space Ω is abstract but "sufficiently rich" (Appendix A.1) → Setting.rich: a uniform random variable independent of θ and of the principal's information G_L; reason: the constructions of agent learning processes in the proofs (e.g. Lemmas 3–5, Theorem 2) need extra randomness; an independent uniform variable generates every such extension
--   - encoding: the right-continuous posterior martingale µ_l = E[θ|F_l] evaluated at a stopping level ℓ → belief = E[θ | F_ℓ] for the stopped σ-algebra F_ℓ; reason: optional sampling for the right-continuous posterior martingale; the two agree a.s.
--   - reading: expectations E[U(µ_ℓ,ℓ) − φ_ℓ] of extended-real payoffs (not defined in the paper) → E[X⁺] − E[X⁻] if E[X⁻] < ∞, and −∞ otherwise; reason: a level prohibited by a +∞ tax with positive probability gives the agent −∞
--   - encoding: ℓ*(φ,F,U), the largest solution of (O), exists (Online Appendix VI.1) → a choice of the a.s.-unique largest solution; payoff 0 (no development) if none exists; reason: the fallback is never used when the existence claim of Online Appendix VI.1 holds
--   - reading: "increasing convex g" (Assumption 1) → strictly increasing convex g; reason: "increasing" read as strictly increasing; the constructed preferences of the proofs (U = εV, piecewise-linear g) are strictly increasing, and l*_{g∘V}(1) = L needs it
--   - reading: the agent first decides whether to participate (§2.5) → the payoff E[V(µ_ℓ*, ℓ*(φ,F,U))] at the largest solution of (O), as displayed in (L), (D) and the dominance criterion; reason: the displayed objectives contain no participation stage; it enters only the revenue extension (Proposition 6)
--   - reading: conditions (i)–(ii) on the state laws P_θ of the principal's signal → imposed when 0 < µ_{0−} < 1, with (ii) for levels l' > l of L in place of l + ε and log Λ < −M written Λ < e^{−M}; reason: P_θ = P(·|θ) is determined by P only when both states have positive probability; for a discrete L the later levels play the role of l + ε
--   - reading: "to ease exposition, we will assume ℓ̄ is the unique solution" (§3, p. 16) → hypothesis UniquePrincipalOpt S; reason: the standing assumption of §3, used in the proof of this result
--   - reading: "φ* is the only time-consistent and dually-robust mechanism" → every such mechanism is equivalent to φ* (EquivMech); reason: the proof (p. 72) concludes that φ is constant up to ℓ̄ and hence "equivalent to our adaptive sandbox"
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Theorem 3, p. 25

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Theorem 3 (Time-consistency)** (arXiv:2408.17398v2, Theorem 3, p. 25). The adaptive sandbox
`φ*` is time-consistent. If the technology space `L` is finite, then `φ*` is the only time-consistent
and dually-robust mechanism: every time-consistent dually-robust mechanism is equivalent to `φ*`.

**Formalization Note** Uniqueness is up to equivalence (`EquivMech`, §2.4), the sense in which the
proof (p. 72) concludes. `ℓ̄` is the a.s. unique direct-experimentation solution (p. 16). -/
theorem theorem_3 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) :
    TimeConsistent S (sandbox ℓbar) ∧
      (L.carrier.Finite → ∀ φ, SolvesD S φ → TimeConsistent S φ → EquivMech S φ (sandbox ℓbar)) := by sorry

end RobustTechReg

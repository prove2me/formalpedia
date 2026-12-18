-- Prove2me | Theorems.hex_48.hex_bc.Thm_RobustTechReg_theorem_2
-- name    : RobustTechReg.theorem_2
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:49:10.536413+00:00
-- url     : https://prove2.me/theorems/48bcdefa-fc21-5b49-9ebb-034ecb31ae85
-- title:
--   Theorem 2 — $\varphi^*$ is undominated and dominates every other regular dually-robust mechanism
-- statement:
--   **Theorem 2.** The adaptive sandbox $\varphi^*$ is undominated. If the regulator chooses among regular mechanisms, all other dually-robust mechanisms are dominated by $\varphi^*$: every dually-robust, regular mechanism that is not equivalent to $\varphi^*$ is dominated by $\varphi^*$.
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
--   - reading: "all other dually-robust mechanisms" → dually-robust regular mechanisms not equivalent to φ* (EquivMech: φ = φ* + α, α known at the lowest level); reason: equivalent mechanisms induce the same stopping levels and payoffs and cannot be dominated; the proof of Theorem 2 (p. 68) concludes with equivalence in this sense
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Theorem 2, p. 21

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Theorem 2** (arXiv:2408.17398v2, Theorem 2, p. 21). The adaptive sandbox `φ*` is undominated.
If the regulator chooses among regular mechanisms, all other dually-robust mechanisms are dominated
by `φ*`: every dually-robust regular mechanism that is not equivalent to `φ*` is dominated by `φ*`.

**Formalization Note** "Other" mechanisms are those not equivalent to `φ*` (`EquivMech`, §2.4): an
equivalent mechanism induces the same stopping levels and payoffs, so it cannot be dominated.
`ℓ̄` is the a.s. unique solution of the direct experimentation problem (standing assumption, p. 16). -/
theorem theorem_2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) :
    Undominated S (sandbox ℓbar) ∧
      ∀ φ, SolvesD S φ → IsRegular S φ → ¬ EquivMech S φ (sandbox ℓbar) →
        Dominates S (sandbox ℓbar) φ := by sorry

end RobustTechReg

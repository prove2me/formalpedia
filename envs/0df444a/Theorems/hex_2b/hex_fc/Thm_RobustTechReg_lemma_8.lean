-- Prove2me | Theorems.hex_2b.hex_fc.Thm_RobustTechReg_lemma_8
-- name    : RobustTechReg.lemma_8
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:49:58.320277+00:00
-- url     : https://prove2.me/theorems/2bfce935-8df2-5909-86e3-5dc3d68f81ed
-- title:
--   Lemma 8 — $\varphi^*$ dominates dually-robust mechanisms that decrease up to $\bar\ell$ (corrected: not equivalent to $\varphi^*$)
-- statement:
--   **Lemma 8.** Every mechanism $\varphi\in\Phi^*$ with $\varphi_{\ell_1}\ge\varphi_{\ell_2}$ a.s. for all $\mathcal G$-stopping levels $\ell_1\le\ell_2\le\bar\ell$, and not equivalent to $\varphi^*$, is dominated by $\varphi^*$.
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
--   - correction: every such φ ∈ Φ* is dominated by φ* → every such φ not equivalent to φ* is dominated by φ*; reason: φ = φ* satisfies the hypotheses but is not dominated by itself (dominance requires a strict inequality somewhere); the same holds for every mechanism equivalent to φ*, whose payoffs coincide with those of φ*. Excluded: the mechanisms equivalent to φ*
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Lemma 8, p. 63

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Lemma 8** (arXiv:2408.17398v2, Lemma 8, p. 63; corrected: `φ` not equivalent to `φ*`). Every
mechanism `φ ∈ Φ*` with `φ(ℓ₁) ≥ φ(ℓ₂)` a.s. for all `G`-stopping levels `ℓ₁ ≤ ℓ₂ ≤ ℓ̄`, and not
equivalent to `φ*`, is dominated by `φ*`.

**Formalization Note** As printed the lemma includes `φ = φ*` (and every mechanism equivalent to it),
which cannot be dominated by `φ*` since the payoffs coincide for every `(F, U)`; such mechanisms are
excluded. `ℓ̄` is the a.s. unique direct-experimentation solution (p. 16). -/
theorem lemma_8 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (φ : L.Lvl → Ω → EReal) (hφ : SolvesD S φ)
    (hdec : ∀ ℓ₁ ℓ₂, IsStopLevel S.G ℓ₁ → IsStopLevel S.G ℓ₂ →
      (∀ᵐ ω ∂M.P, ℓ₁ ω ≤ ℓ₂ ω ∧ ℓ₂ ω ≤ ℓbar ω) → ∀ᵐ ω ∂M.P, φ (ℓ₂ ω) ω ≤ φ (ℓ₁ ω) ω)
    (hne : ¬ EquivMech S φ (sandbox ℓbar)) :
    Dominates S (sandbox ℓbar) φ := by sorry

end RobustTechReg

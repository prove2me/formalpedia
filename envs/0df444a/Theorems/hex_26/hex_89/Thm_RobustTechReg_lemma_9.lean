-- Prove2me | Theorems.hex_26.hex_89.Thm_RobustTechReg_lemma_9
-- name    : RobustTechReg.lemma_9
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:25.100648+00:00
-- url     : https://prove2.me/theorems/2689c94a-c38b-5ba5-b231-bfaf89765c32
-- title:
--   Lemma 9 — a conditionally dominating deviation must keep the limit after $\bar\ell$
-- statement:
--   **Lemma 9.** In the proof of Theorem 3, let $\ell_0$ be a $\mathcal G$-stopping level, $\varphi'\in\Phi$ a mechanism that weakly conditionally dominates $\varphi^*$ upon stopping at $\ell_0$ (for every $(\mathcal F,U)$ and $A\in\mathcal G_{\ell_0}$), $A\in\mathcal G_{\ell_0}$ and $A^<_{\ell_0}=A\cap\{\ell_0<\bar\ell\}$. For every $\mathcal G$-stopping level $\ell_1>\bar\ell$: $\varphi'_{\ell_1}=+\infty$ a.s. on $\{\varphi'_{\ell_0}>-\infty\}\cap A^<_{\ell_0}$, and $\varphi'_{\ell_1}>-\infty$ a.s. on $\{\varphi'_{\ell_0}=-\infty\}\cap A^<_{\ell_0}$.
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
--   - reading: φ′ "conditionally dominates φ* upon stopping at ℓ₀" (context of the proof) → the inequality part of conditional dominance (CondWeakDom on {ℓ* = ℓ₀}); reason: the proof of Lemma 9 (Online Appendix I.3) derives a strict violation of the inequality; the strict part is not used
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Lemma 9, p. 69

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Lemma 9** (arXiv:2408.17398v2, Lemma 9, p. 69). In the proof of Theorem 3: let `ℓ₀` be a
`G`-stopping level, `φ' ∈ Φ` a mechanism that (weakly) conditionally dominates `φ*` upon stopping at
`ℓ₀`, `A ∈ G_{ℓ₀}` and `A^<_{ℓ₀} := A ∩ {ℓ₀ < ℓ̄}`. For every `G`-stopping level `ℓ₁ > ℓ̄`,
`φ'_{ℓ₁} = +∞` a.s. on `{φ'_{ℓ₀} > −∞} ∩ A^<_{ℓ₀}`, and `φ'_{ℓ₁} > −∞` a.s. on
`{φ'_{ℓ₀} = −∞} ∩ A^<_{ℓ₀}`.

**Formalization Note** The hypothesis on `φ'` is the inequality part of conditional dominance upon
stopping at `ℓ₀` (for every `(F, U)` and every `A ∈ G_{ℓ₀}`), which is all the proof uses.
`ℓ̄` is the a.s. unique direct-experimentation solution (p. 16). -/
theorem lemma_9 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (ℓ₀ : Ω → L.Lvl) (hℓ₀ : IsStopLevel S.G ℓ₀)
    (φ' : L.Lvl → Ω → EReal) (hφ' : InPhi S φ')
    (hdom : CondWeakDom S (sandbox ℓbar) φ' ℓ₀ (stopEvent S (sandbox ℓbar) ℓ₀))
    (A : Set Ω) (hA : MeasurableSet[stopSigma S.G ℓ₀] A) (ℓ₁ : Ω → L.Lvl)
    (hℓ₁ : IsStopLevel S.G ℓ₁) (hℓ₁gt : ∀ᵐ ω ∂M.P, ℓbar ω < ℓ₁ ω) :
    (∀ᵐ ω ∂M.P, (φ' (ℓ₀ ω) ω ≠ ⊥ ∧ ω ∈ A ∧ ℓ₀ ω < ℓbar ω) → φ' (ℓ₁ ω) ω = ⊤) ∧
      (∀ᵐ ω ∂M.P, (φ' (ℓ₀ ω) ω = ⊥ ∧ ω ∈ A ∧ ℓ₀ ω < ℓbar ω) → φ' (ℓ₁ ω) ω ≠ ⊥) := by sorry

end RobustTechReg

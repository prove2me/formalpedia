-- Prove2me | Theorems.hex_40.hex_28.Thm_RobustTechReg_theorem3_cond_hard_limit_v2
-- name    : RobustTechReg.theorem3_cond_hard_limit_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:10:29.67984+00:00
-- url     : https://prove2.me/theorems/402882cd-f7aa-58d7-b00d-aaacca95b768
-- title:
--   Time-consistency: a conditionally dominating deviation imposes the pathwise hard limit $\bar\ell$ (Lemma 9)
-- statement:
--   This is the pathwise hard limit that a deviation must impose if it conditionally dominates the adaptive sandbox (Lemma 9 of the source, together with its counterpart on the stopping event in Case A of the proof of Theorem 3).
--
--   Let $L$ be finite and let both states have positive probability: $0<\mu_{0-}<1$. Assume the principal's optimal stopping problem $\sup_\ell E[V(\mu_\ell,\ell)]$ over $\mathcal G$-stopping levels has an a.s. unique solution, whose largest version is $\bar\ell$, and let $\varphi^*=\varphi^*(\bar\ell)$ be the adaptive sandbox. Let $h$ be a $\mathcal G$-stopping level and let $\varphi'$ be an adaptive mechanism such that
--
--   1. $\varphi'\in\Phi$;
--   2. its continuation problems $\sup_{s\ge h}E[U(\mu_s,s)-\varphi'_s]$ are well posed;
--   3. it gives no infinite subsidy: $\varphi'_s>-\infty$ a.s. for every $\mathcal G$-stopping level $s$.
--
--   **Continuation case.** If $\varphi'$ weakly conditionally dominates $\varphi^*$ at $h$ on the continuation event $\{\ell^*(\varphi^*)>h\}$, then for every $\mathcal G$-stopping level $s$,
--   $$
--   \varphi'_s=+\infty\quad\text{a.s. on }\{h<\bar\ell<s\}.
--   $$
--
--   **Stopping case.** If $\varphi'$ weakly conditionally dominates $\varphi^*$ at $h$ on the stopping event $\{\ell^*(\varphi^*)=h\}$, then for every $\mathcal G$-stopping level $s$,
--   $$
--   \varphi'_s=+\infty\quad\text{a.s. on }\{h=\bar\ell<s\}.
--   $$
--
--   In words, after $h$ the deviation must forbid, path by path, any development beyond the direct-experimentation level $\bar\ell$. This strengthens the integrated limit $E[(\varphi'_s)^+\mathbf 1_A]=+\infty$ of the conditional Lemma 4 to an almost-sure statement, exactly as Corollary 1 strengthens Lemma 4 in the unconditional problem. It is the hard-limit part of the argument that a conditionally dominating deviation coincides with the sandbox.
--
--   **Formalization Note** The conditional dominance hypotheses are `CondWeakDom S (sandbox ℓbar) φ h (contEvent …)` and `CondWeakDom S (sandbox ℓbar) φ h (stopEvent …)`; the agent's response to $\varphi'$ is the largest solution of the continuation problem from $h$ (`contLStar`).
-- source:
--   Robust Technology Regulation, arXiv:2408.17398v2, Appendix A.6 (Proof of Theorem 3), Lemma 9 (p. 69) and Case A (pp. 68-69); proof in Online Appendix I.3; unconditional analogue: Lemma 4 and Corollary 1 (pp. 55-58)

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem3_cond_hard_limit_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hfin : L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1) (h : Ω → L.Lvl)
    (hh : IsStopLevel S.G h) (φ : L.Lvl → Ω → EReal) (hφ : InPhi_v2 S φ)
    (hwp : ContWellPosed S φ) (hninf : NoInfSubsidy S φ) :
    (CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h) →
      ∀ s : Ω → L.Lvl, IsStopLevel S.G s →
        ∀ᵐ ω ∂M.P, h ω < ℓbar ω → ℓbar ω < s ω → φ (s ω) ω = ⊤) ∧
    (CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h) →
      ∀ s : Ω → L.Lvl, IsStopLevel S.G s →
        ∀ᵐ ω ∂M.P, h ω = ℓbar ω → ℓbar ω < s ω → φ (s ω) ω = ⊤) := by sorry
end RobustTechReg

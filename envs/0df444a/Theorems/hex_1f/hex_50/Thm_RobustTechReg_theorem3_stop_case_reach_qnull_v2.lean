-- Prove2me | Theorems.hex_1f.hex_50.Thm_RobustTechReg_theorem3_stop_case_reach_qnull_v2
-- name    : RobustTechReg.theorem3_stop_case_reach_qnull_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:01:15.103427+00:00
-- url     : https://prove2.me/theorems/1f500e34-6073-5475-ae27-e69417e38175
-- title:
--   Time-consistency, stopping case: reachable infinite subsidy, some level after $h$ allowed
-- statement:
--   Let $L$ be finite and $0<\mu_{0-}<1$. Let $\bar\ell$ be the principal's (largest, a.s. unique) optimal direct-experimentation stopping level, let $\varphi^*$ be the adaptive sandbox it induces ($\varphi^*_s=0$ for $s\le\bar\ell$, $\varphi^*_s=+\infty$ for $s>\bar\ell$), and let $h$ be a $G$-stopping level. Let $\varphi'\in\Phi$ be an adaptive mechanism whose continuation problems $\sup_{s\ge h}E[U(\mu_s,s)-\varphi'_s]$ all have largest solutions $\ell'=\ell'(F,U)$.
--
--   Assume that
--
--   1. an infinite subsidy of $\varphi'$ can be reached after $h$: there is a $G$-stopping level $t$ with $P(t\ge h,\ \varphi'_t=-\infty)>0$;
--   2. almost surely some level after $h$ is not prohibited:
--
--   $$
--   P\bigl(\varphi'_l=+\infty\ \text{for all } l\ge h\bigr)=0 .
--   $$
--
--   Then $\varphi'$ does not conditionally dominate $\varphi^*$ on the stopping event $\{\ell^*(\varphi^*,F,U)=h\}$.
--
--   This is the remaining case of `theorem3_stop_case_reach_v2`. When every level after $h$ is prohibited with positive probability, conditional weak dominance forces $\{h<\bar\ell\}$ to be null, and the claim follows without any assumption on subsidies.
-- source:
--   Koh--Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Appendix A.6 (Proof of Theorem 3, pp. 68-71), "phi* is time-consistent upon stopping", Case B, Lemma 9 and the remark following it, for deviations whose value -infinity is reached after h.

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem3_stop_case_reach_qnull_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hfin : L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1) (h : Ω → L.Lvl)
    (hh : IsStopLevel S.G h) (φ : L.Lvl → Ω → EReal) (hφ : InPhi_v2 S φ)
    (hwp : ContWellPosed S φ)
    (hreach : ∃ t, IsStopLevel S.G t ∧ M.P {ω | h ω ≤ t ω ∧ φ (t ω) ω = ⊥} ≠ 0)
    (hQ : M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} = 0) :
    ¬ CondDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h) := by sorry
end RobustTechReg

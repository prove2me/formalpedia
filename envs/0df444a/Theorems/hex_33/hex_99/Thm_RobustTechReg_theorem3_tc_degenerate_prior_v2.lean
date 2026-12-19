-- Prove2me | Theorems.hex_33.hex_99.Thm_RobustTechReg_theorem3_tc_degenerate_prior_v2
-- name    : RobustTechReg.theorem3_tc_degenerate_prior_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:10:24.9338+00:00
-- url     : https://prove2.me/theorems/339970e2-037a-517f-93e8-97d0dfbfcd0e
-- title:
--   Time-consistency of the adaptive sandbox under a degenerate prior ($\mu_{0-}\in\{0,1\}$)
-- statement:
--   This is the degenerate-prior case of the time-consistency part of Theorem 3.
--
--   Let $\bar\ell$ be the principal's (largest) optimal direct-experimentation stopping level, and assume the direct-experimentation problem has an a.s. unique solution. Suppose the common prior $\mu_{0-}=P(\theta=1)$ is degenerate:
--
--   $$
--   \mu_{0-}\in\{0,1\}.
--   $$
--
--   Then the adaptive sandbox $\varphi^*$ induced by $\bar\ell$ ($\varphi^*_s=0$ for $s\le\bar\ell$, $\varphi^*_s=+\infty$ for $s>\bar\ell$) is time-consistent: for every $G$-stopping level $h$, no mechanism $\varphi'\in\Phi$ with well-posed continuation problems conditionally dominates $\varphi^*$, either on the stopping event $\{\ell^*=h\}$ or on the continuation event $\{\ell^*>h\}$.
--
--   When the state is known in advance, there is nothing to learn. If $\mu_{0-}=1$, then $\bar\ell=L$ and every sandbox agent experiments up to $L$, which maximizes $v(1,\cdot)$ pathwise. If $\mu_{0-}=0$, then $\bar\ell=0$ and the agent stops at the lowest level, which maximizes $v(0,\cdot)$ pathwise. In both cases no deviation can improve the principal's payoff, even conditionally. Together with the non-degenerate cases $0<\mu_{0-}<1$, this covers all priors in the finite-$L$ time-consistency statement.
--
--   **Formalization Note** The statement uses the second-version time-consistency `TimeConsistent_v2`: deviations range over `InPhi_v2` mechanisms with well-posed continuation problems. No finiteness of $L$ is needed in this case.
-- source:
--   Koh--Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Section 3.3 (Theorem 3, p. 25) and Appendix A.6 (Proof of Theorem 3, pp. 68-70): degenerate-prior case of the sufficiency direction.

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem3_tc_degenerate_prior_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hdeg : M.prior = 0 ∨ M.prior = 1) :
    TimeConsistent_v2 S (sandbox ℓbar) := by sorry
end RobustTechReg

-- Prove2me | Theorems.hex_3c.hex_67.Thm_RobustTechReg_theorem3_sandbox_tc_v2
-- name    : RobustTechReg.theorem3_sandbox_tc_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:08:53.267667+00:00
-- url     : https://prove2.me/theorems/3c67c2b2-f26b-58f8-89ec-be606e6814b5
-- title:
--   Theorem 3 (first part): the adaptive sandbox is time-consistent
-- statement:
--   First claim of Theorem 3: **the adaptive sandbox is time-consistent.**
--
--   Let $\bar\ell$ be the a.s. unique solution of the principal's direct-experimentation problem, and let $\varphi^*$ be the adaptive sandbox, which charges $0$ at levels $\ell\le\bar\ell$ and $+\infty$ above $\bar\ell$. Then $\varphi^*$ is time-consistent.
--
--   Concretely, for every $\mathcal G$-stopping level $\ell_0$ the following hold.
--
--   1. *Stopping.* No admissible mechanism $\varphi'\in\Phi$ conditionally dominates $\varphi^*$ on the event $\{\ell^*(\varphi^*,F,U)=\ell_0\}$ that the agent stops at $\ell_0$.
--   2. *Continuing.* No admissible mechanism conditionally dominates $\varphi^*$ on the event $\{\ell^*(\varphi^*,F,U)>\ell_0\}$ that she continues.
--
--   Here $\varphi'$ conditionally dominates $\varphi^*$ on an event $E$ if, for every learning process $F$, every agent preference $U$ and every $A\in\mathcal G_{\ell_0}$,
--
--   $$
--   \mathbb E\big[V(\mu_{\ell^*},\ell^*)\,\mathbf 1_{A\cap E}\big]\le\mathbb E\big[V(\mu_{\ell'},\ell')\,\mathbf 1_{A\cap E}\big],
--   $$
--
--   with strict inequality for some $(F,U,A)$. In this display $\ell^*$ is the agent's stopping level under $\varphi^*$, and $\ell'$ is her largest optimal continuation from $\ell_0$ under $\varphi'$.
--
--   The proof in the source (Appendix A.6, pp. 68–71) reuses the construction showing that $\varphi^*$ is undominated (Theorem 2, Step 2), started at $\ell_0$ instead of at $0$.
--
--   **Formalization Note** Time-consistency is `TimeConsistent_v2`: deviations range over `InPhi_v2` mechanisms with well-posed continuation problems (`ContWellPosed`). The technology space $L$ is either finite or an interval.
-- source:
--   Robust Technology Regulation, arXiv:2408.17398v2, Theorem 3 (p. 25), proof in Appendix A.6 (pp. 68-71)

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem3_sandbox_tc_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S) :
    TimeConsistent_v2 S (sandbox ℓbar) := by sorry
end RobustTechReg

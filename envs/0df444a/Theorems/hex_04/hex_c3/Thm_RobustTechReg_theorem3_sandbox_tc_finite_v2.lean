-- Prove2me | Theorems.hex_04.hex_c3.Thm_RobustTechReg_theorem3_sandbox_tc_finite_v2
-- name    : RobustTechReg.theorem3_sandbox_tc_finite_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:18:30.047234+00:00
-- url     : https://prove2.me/theorems/04c30195-4806-5c71-bae9-b44801efd414
-- title:
--   Theorem 3 (first part, finite $L$): the sandbox is time-consistent
-- statement:
--   First claim of Theorem 3 for a finite technology space $L$: **the adaptive sandbox is time-consistent.**
--
--   Let $\bar\ell$ be the a.s. unique solution of the principal's direct-experimentation problem, and let $\varphi^*$ be the adaptive sandbox, which charges $0$ at levels $\ell\le\bar\ell$ and $+\infty$ above $\bar\ell$. For every $\mathcal G$-stopping level $\ell_0$, no admissible mechanism $\varphi'\in\Phi$ with well-posed continuation problems conditionally dominates $\varphi^*$, either
--
--   1. on the event $\{\ell^*(\varphi^*,F,U)=\ell_0\}$ that the agent stops at $\ell_0$, or
--   2. on the event $\{\ell^*(\varphi^*,F,U)>\ell_0\}$ that she continues.
--
--   Conditional dominance means: for every learning process $F$, preference $U$ and $A\in\mathcal G_{\ell_0}$,
--
--   $$
--   \mathbb E\big[V(\mu_{\ell^*},\ell^*)\,\mathbf 1_{A\cap E}\big]\le\mathbb E\big[V(\mu_{\ell'},\ell')\,\mathbf 1_{A\cap E}\big],
--   $$
--
--   with strict inequality for some $(F,U,A)$. Here $\ell'$ is the agent's largest optimal continuation from $\ell_0$ under $\varphi'$.
--
--   This is the case of [Theorem 3, first part](p2m:theorem/3c67c2b2-f26b-58f8-89ec-be606e6814b5) for this kind of technology space; the source proves it in Appendix A.6 (pp. 68–71).
--
--   **Formalization Note** The hypothesis `L.carrier.Finite` selects the discrete case of the standing assumption on $L$.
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
theorem theorem3_sandbox_tc_finite_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hfin : L.carrier.Finite) :
    TimeConsistent_v2 S (sandbox ℓbar) := by sorry
end RobustTechReg

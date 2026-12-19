-- Prove2me | Theorems.hex_1e.hex_3d.Thm_RobustTechReg_sandbox_admissible_deviation_v2
-- name    : RobustTechReg.sandbox_admissible_deviation_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:17:23.725122+00:00
-- url     : https://prove2.me/theorems/1e3dcfd1-70e0-5d21-9d1a-0db66dcc8a5d
-- title:
--   The adaptive sandbox is in $\Phi$ and its continuation problems are well posed
-- statement:
--   **The adaptive sandbox is an admissible deviation for time-consistency.**
--
--   Let $\bar\ell$ be any $\mathcal G$-stopping level and let $\varphi^{\bar\ell}$ be the adaptive sandbox it induces (Definition 1):
--
--   $$
--   \varphi^{\bar\ell}_s=\begin{cases}0,& s\le\bar\ell,\\ +\infty,& s>\bar\ell.\end{cases}
--   $$
--
--   Then:
--
--   1. $\varphi^{\bar\ell}\in\Phi$ (conditions (i)–(iii) of §2.4, progressive measurability, and, for every learning process $\mathcal F$ and agent preference $U$, the agent's problem (O) has a largest solution);
--   2. for every learning process $\mathcal F$, agent preference $U$, and $\mathcal G$-stopping level $h$, the continuation problem
--   $$
--   \sup_{s\ge h,\ s\ \mathcal F\text{-stopping}} E\big[U(\mu_s,s)-\varphi^{\bar\ell}_s\big]
--   $$
--   has a largest solution.
--
--   These are exactly the admissibility requirements on a deviation $\varphi'$ in the definition of time-consistency (§3.3). The result is used whenever the sandbox serves as the deviation that conditionally dominates another mechanism, as in the converse part of Theorem 3, and when the continuation behaviour of the sandbox itself is analysed.
--
--   **Formalization Note** When $h\le\bar\ell$ a.s., the largest continuation solution is built as in Online Appendix VI.1, from countable suprema and infima of near-optimal stopping levels between $h$ and $\bar\ell$ (right-continuity of $\mathcal F$ makes the infimum a stopping level). Otherwise every continuation level has objective $-\infty$, and the constant top level is the largest solution.
-- source:
--   Koh & Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2: Definition 1 (p. 16), §3.3 time-consistency (pp. 24-25), Online Appendix VI.1 'Existence of optimal stopping levels' (pp. OA-24-25)

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem sandbox_admissible_deviation_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω}
    {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsStopLevel S.G ℓbar) :
    InPhi_v2 S (sandbox ℓbar) ∧ ContWellPosed S (sandbox ℓbar) := by sorry
end RobustTechReg

-- Prove2me | Theorems.hex_3d.hex_9d.Thm_OAI_Problem356_StationaryMap_hasFDerivAt_statePotential
-- name    : OAI.Problem356.StationaryMap.hasFDerivAt_statePotential
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T20:20:46.083984+00:00
-- url     : https://prove2.me/theorems/3d9d3b95-2dbf-4150-8780-5f1825d4a4c9
-- title:
--   The stationary map is the state derivative of the local potential
-- statement:
--   Let $\phi(x)=|x|^{-1}$ on a real inner product space, $a$ a vector and $y$ a parameter. For a state $s=(s_1,s_2)$ with $s_1\ne y$, $s_1\ne s_2$, $s_2\ne y$, the state potential
--   $$
--   \phi(s_1-y)+\phi(s_1-s_2)+\phi(s_2-y)-\bigl(\tfrac52-10|s_1|^2\bigr)-\bigl(\tfrac54\langle a,s_2+a\rangle-10|s_2+a|^2\bigr)
--   $$
--   has derivative at $s$ equal to the linear form $(u,v)\mapsto\langle G_1,u\rangle+\langle G_2,v\rangle$, where $G=(G_1,G_2)$ is the stationary map.
--
--   So zeros of the stationary map are exactly the critical points of the local potential in the state.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/CoulombTransport/StationaryMap.lean#L84-L103

import Mathlib
import Definitions.hex_dd.hex_ab.Def_CoulombCounterexample
import Definitions.hex_aa.hex_91.Def_OAI_Analysis_CoulombTransport_AxisHessian
import Definitions.hex_96.hex_c1.Def_OAI_Analysis_CoulombTransport_BranchCoupling
import Definitions.hex_e4.hex_da.Def_OAI_Analysis_CoulombTransport_CoulombEstimates
import Definitions.hex_8c.hex_12.Def_OAI_Analysis_CoulombTransport_BranchSeparation
import Definitions.hex_b8.hex_24.Def_OAI_Analysis_CoulombTransport_GraphBridge
import Definitions.hex_a3.hex_dd.Def_OAI_Analysis_CoulombTransport_DualCertificate
import Definitions.hex_1f.hex_17.Def_OAI_Analysis_CoulombTransport_OptimalLocalization
import Definitions.hex_ad.hex_4e.Def_OAI_Analysis_CoulombTransport_Calibration
import Definitions.hex_9f.hex_44.Def_OAI_Analysis_CoulombTransport_CertificateAttainment
import Definitions.hex_f6.hex_b4.Def_OAI_Analysis_CoulombTransport_SplitMeasure
import Definitions.hex_e5.hex_a7.Def_OAI_Analysis_CoulombTransport_PartitionLabel
import Definitions.hex_17.hex_ab.Def_OAI_Analysis_CoulombTransport_CenterCertificate
import Definitions.hex_db.hex_bb.Def_OAI_Analysis_CoulombTransport_CommonBranches
import Definitions.hex_68.hex_ab.Def_OAI_Analysis_CoulombTransport_DensityMeasure
import Definitions.hex_2f.hex_09.Def_OAI_Analysis_CoulombTransport_ComponentPotential
import Definitions.hex_eb.hex_77.Def_OAI_Analysis_CoulombTransport_LocalImplicit
import Definitions.hex_ff.hex_6d.Def_OAI_Analysis_CoulombTransport_HessianCLM
import Definitions.hex_b3.hex_c9.Def_OAI_Analysis_CoulombTransport_CoulombCalculus
import Definitions.hex_3c.hex_86.Def_OAI_Analysis_CoulombTransport_StationaryEquation
import Definitions.hex_08.hex_ed.Def_OAI_Analysis_CoulombTransport_HessianMatrix
import Definitions.hex_83.hex_85.Def_OAI_Analysis_CoulombTransport_CoulombCoercivity
import Definitions.hex_1f.hex_26.Def_OAI_Analysis_CoulombTransport_LocalCertificate
import Definitions.hex_e6.hex_6d.Def_OAI_Analysis_CoulombTransport_StationaryMap

open OAI OAI.Problem356 OAI.Problem356.StationaryMap
universe uE
open scoped RealInnerProductSpace
open CoulombCalculus
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem OAI.Problem356.StationaryMap.hasFDerivAt_statePotential (a y : E) {s : E × E}
    (hxy : s.1 ≠ y) (hxz : s.1 ≠ s.2) (hzy : s.2 ≠ y) :
    HasFDerivAt (statePotential a y) (stateDifferential a y s) s := by sorry

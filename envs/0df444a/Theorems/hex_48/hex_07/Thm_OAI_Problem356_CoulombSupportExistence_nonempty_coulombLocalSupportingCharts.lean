-- Prove2me | Theorems.hex_48.hex_07.Thm_OAI_Problem356_CoulombSupportExistence_nonempty_coulombLocalSupportingCharts
-- name    : OAI.Problem356.CoulombSupportExistence.nonempty_coulombLocalSupportingCharts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T20:41:19.980961+00:00
-- url     : https://prove2.me/theorems/4807d7d8-fa36-4c20-85ab-7d7ef03cc39f
-- title:
--   The Coulomb branches carry exact local supporting potentials
-- statement:
--   For an axis $k$, consider the local potential $F(y,(s_1,s_2))$ (the Coulomb cost of $(s_1,y,s_2)$ minus the prescribed potentials at $s_1$ and $s_2$) and its stationarity map $G$ with $K=20$, at the reference point $(e_k,(0,-e_k))$. Then local supporting charts exist. For every outer point $y$ near $e_k$, the stationary branch point is the unique minimizer of $F(y,\cdot)$ near $(0,-e_k)$, with value
--   $$
--   V(y)=\min_{s}F(y,s)
--   $$
--   analytic in $y$.
--
--   The minimum value $V$ is the supporting potential at the moving outer point, and equality holds exactly on the branch.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/CoulombTransport/CoulombSupportExistence.lean#L43-L99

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
import Definitions.hex_f0.hex_45.Def_OAI_Analysis_CoulombTransport_LocalBranchMeasure
import Definitions.hex_10.hex_5e.Def_OAI_Analysis_CoulombTransport_SmoothPushforward
import Definitions.hex_1a.hex_fc.Def_OAI_Analysis_CoulombTransport_GluedCertificate
import Definitions.hex_b5.hex_64.Def_OAI_Analysis_CoulombTransport_GoodTypePermutation
import Definitions.hex_9c.hex_5d.Def_OAI_Analysis_CoulombTransport_IsometryTransport
import Definitions.hex_98.hex_49.Def_OAI_Analysis_CoulombTransport_SmoothBranchMarginal
import Definitions.hex_8c.hex_7d.Def_OAI_Analysis_CoulombTransport_StateDual
import Definitions.hex_f7.hex_09.Def_OAI_Analysis_CoulombTransport_CoulombSupportExistence

open OAI OAI.Problem356 OAI.Problem356.CoulombSupportExistence
open Filter Set
open scoped Topology ContDiff RealInnerProductSpace
open CoulombCalculus GeometryJets LocalGeometry

theorem OAI.Problem356.CoulombSupportExistence.nonempty_coulombLocalSupportingCharts (k : Fin 3) :
    Nonempty (LocalSupportingCharts
      (StationaryMap.jointPotential (axisVector k))
      (stationaryEquation 20 (axisVector k))
      (axisVector k) (0, -axisVector k)) := by sorry

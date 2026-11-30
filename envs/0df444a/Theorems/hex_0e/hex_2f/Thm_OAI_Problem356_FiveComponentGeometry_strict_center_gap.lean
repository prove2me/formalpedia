-- Prove2me | Theorems.hex_0e.hex_2f.Thm_OAI_Problem356_FiveComponentGeometry_strict_center_gap
-- name    : OAI.Problem356.FiveComponentGeometry.strict_center_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T20:43:41.39223+00:00
-- url     : https://prove2.me/theorems/0e2f03bf-9c33-4c62-bd49-cd695eedb0ae
-- title:
--   The actual potentials have strict gaps at bad center types
-- statement:
--   Work in $\mathbb{R}^3$ with the three-body Coulomb cost $c(x,y,z)=|x-y|^{-1}+|x-z|^{-1}+|y-z|^{-1}\in[0,\infty]$. The five centers are $P_0=0$, $P_1=e_0$, $P_2=-e_0$, $P_3=e_1$, $P_4=-e_1$, where $e_0=(1,0,0)$ and $e_1=(0,1,0)$. Let $C_1,C_2$ be local supporting charts of the local Coulomb problem at $P_1$ and $P_3$, with value functions $V_1,V_2$. The five potentials are $v_0(x)=\frac52-10|x|^2$, $v_1=V_1$, $v_2(z)=\frac54\langle P_1,z+P_1\rangle-10|z+P_1|^2$, $v_3=V_2$ and $v_4(z)=\frac54\langle P_3,z+P_3\rangle-10|z+P_3|^2$. A triple is a branch contact if it is a permutation of $(\mathrm{central}(y),y,\mathrm{opposite}(y))$ for a chart parameter $y$ of $C_1$ or $C_2$. If an ordered index triple $(i,j,k)$ is not good, i.e. $\{i,j,k\}\notin\{\{0,1,2\},\{0,3,4\}\}$, then
--   $$
--   v_i(P_i)+v_j(P_j)+v_k(P_k)<c(P_i,P_j,P_k) .
--   $$
--
--   At the centers the five potentials take exactly the values of the finite center certificate.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/CoulombTransport/FiveComponentGeometry.lean#L100-L119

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
import Definitions.hex_c9.hex_9c.Def_OAI_Analysis_CoulombTransport_FiveComponentGeometry

open OAI OAI.Problem356 OAI.Problem356.FiveComponentGeometry
open Set Filter Metric
open scoped ENNReal InnerProductSpace
open LocalGeometry StationaryMap CenterCertificate

theorem OAI.Problem356.FiveComponentGeometry.strict_center_gap (C₁ : ChartsAt (point 1)) (C₂ : ChartsAt (point 3))
    (i j k : Fin 5) (h : ¬ Good i j k) :
    ENNReal.ofReal (potentials C₁ C₂ i (point i) +
      potentials C₁ C₂ j (point j) + potentials C₁ C₂ k (point k)) <
      coulombCost (point i, (point j, point k)) := by sorry

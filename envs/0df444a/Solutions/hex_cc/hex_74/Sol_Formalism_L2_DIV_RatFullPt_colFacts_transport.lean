-- Prove2me | solution 1 for Formalism.L2.DIV.RatFullPt.colFacts_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:28:40.978298+00:00
-- url     : https://prove2.me/submissions/d4f0c121-b4c1-4c7d-82b0-731d54533285

import Definitions.hex_84.hex_e6.Def_Formalism_LocalToGlobal_IndefiniteRealisationChoice
import Definitions.hex_b6.hex_bf.Def_Formalism_LocalToGlobal_IndefiniteReal_PrimitivePackageFullHecke
import Definitions.hex_83.hex_8c.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_LevelOperatorFixesImage
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_9b.hex_2b.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_RationalColumns_Descent
import Definitions.hex_d9.hex_8b.Def_Formalism_LocalToGlobal_IndefiniteReal_IsometricPeriodsOfUnitHypotheses
import Definitions.hex_02.hex_bb.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_RationalColumns_ColFacts
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.DivisionValues Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.RatFullPt
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {K : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl K Y cX}
namespace Formalism.L2.DIV.RatFullPt
theorem _root_.solution {P : RowSideFamily ex} {Z : DefSub P.A3.fam3.amb3} (hZ : Z = P.Zs) {Dc' : DefCols (P.A3.side3 P.Ps P.ψs Z)}
    {Sp' : SPer Dc'} {S' : IndefData (P.A3.side3 P.Ps P.ψs Z)} {C' : ColData Dc' Sp' S'} (hDc : HEq Dc' P.Dc) (hSp : HEq Sp' P.Sp)
    (hS : HEq S' P.S1) (hC : HEq C' P.C) (h : ColFacts S' C') : ColFacts P.S1 P.C := by
  subst hZ
  obtain rfl := eq_of_heq hDc
  obtain rfl := eq_of_heq hSp
  obtain rfl := eq_of_heq hS
  obtain rfl := eq_of_heq hC
  exact h
end Formalism.L2.DIV.RatFullPt

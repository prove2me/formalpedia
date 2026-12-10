-- Prove2me | solution 1 for Formalism.L2.DIV.FunSharpTop.muMax_heq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T09:48:48.288856+00:00
-- url     : https://prove2.me/submissions/27a86ffa-9ec6-4bd7-adb1-872c04c16db2

import Definitions.hex_4a.hex_0c.Def_Formalism_LocalToGlobal_PtKOfReal
import Definitions.hex_3a.hex_2c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_SharpFunctionalBoundFamily
import Definitions.hex_1e.hex_a8.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_SharpFunctions_PointB
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_c1.hex_dd.Thm_Formalism_FourierDecayAlt_P_Qx5_Z1
import Theorems.hex_d9.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx5_Z2
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst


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
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
  Formalism.L2.RowDataTransport
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.FunSharpTop
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {Kc : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX}
namespace Formalism.L2.DIV.FunSharpTop
theorem _root_.solution {P : RowSideFamily ex} {Z1 Z2 : DefSub P.A3.fam3.amb3} (h : Z1 = Z2) {S1 : IndefData (P.A3.side3 P.Ps P.ψs Z1)}
    {S2 : IndefData (P.A3.side3 P.Ps P.ψs Z2)} (hS : HEq S1 S2) : S1.muMaxRR = S2.muMaxRR := by
  subst h
  cases hS
  rfl
end Formalism.L2.DIV.FunSharpTop

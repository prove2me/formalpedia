-- Prove2me | solution 2 for GlobalTheory.Mem.SJ.CxFacts.ofPrimitive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:52:25.532931+00:00
-- url     : https://prove2.me/submissions/4738b732-30f2-481c-901f-aedff9f0c8c2

import Mathlib
import Definitions.hex_92.hex_c5.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsOrth
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_14.hex_4d.Def_Formalism_LocalToGlobal_IndefiniteReal_IsometricPeriodsOfHypotheses
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_c4.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeOpEqSpanOfFormsTie
import Definitions.hex_6d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeGoodProjectorEqRangeGoodCoordinates
import Definitions.hex_b6.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodPartHasComplexCoordinates
import Theorems.hex_a5.hex_e5.Thm_GlobalTheory_Mem_SJ_evaluationTie_goodPlacement
import Theorems.hex_2a.hex_c8.Thm_Formalism_IndefR_Cx_CxData_theta_eV
import Theorems.hex_8f.hex_4d.Thm_Formalism_IndefR_Cx_coordinates_in_good_part_of_definite
import Theorems.hex_c8.hex_9e.Thm_Formalism_IndefR_Cx_crdZ_of
import Theorems.hex_6e.hex_54.Thm_Formalism_IndefR_Cx_cutRows
import Theorems.hex_cf.hex_5d.Thm_Formalism_IndefR_Cx_isoR_of
import Theorems.hex_ae.hex_85.Thm_Formalism_L2_DIV_DefFam_side_WF
import Theorems.hex_38.hex_5a.Thm_Formalism_L2_DIV_FamIn_side_WF
import Theorems.hex_58.hex_e9.Thm_P2M_Formalism_L2_Indef_Examples__one_wf_bae69f86be42
import Theorems.hex_d3.hex_68.Thm_P2M_Formalism_L2_Indef_Examples__two_wf_0e62dc323dfc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SJ
open Formalism.BasicNotions Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.IndefR.Links NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Bs : DefBase D.what₂.LL} {A : DefAmb Bs}
variable {X : CxData A} {fc : DefSub A → DefFace Bs} {s : Bool}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} (F : Face D A)
variable (X : CxData A.fam.amb) {n : ℕ}
namespace GlobalTheory.Mem.SJ
namespace CxFacts
theorem _root_.solution (hOk : A.fam.Ok n) (hsep : A.fam.TypesSep) (hst : X.zs.Stable) (hin : X.zs.InBlock)
    (hpos : X.H4pos) (hn : NPTie X F.P0 F.P1) (hJ : X.JIsoR (cvOf A F.P0 F.ψ0 F.P1 F.ψ1))
    (hR : X.RatLev F.cr (cvOf A F.P0 F.ψ0 F.P1 F.ψ1) true) (hDn : X.DnLev (cvOf A F.P0 F.ψ0 F.P1 F.ψ1) true)
    (hUp : X.UpLev (cvOf A F.P0 F.ψ0 F.P1 F.ψ1) true) (hB : X.ThmBop true) (hP : X.PartsE true) :
    CxFacts X F.cr (goodSubspaceCoordinateMap F X.zs) where
  wf := A.fam.side_WF hOk F.P1 F.ψ1 X.zs hst hin hsep
  h2 := (cutRows F.cr (cvOf A F.P0 F.ψ0 F.P1 F.ψ1) true (A.fam.side_WF hOk F.P1 F.ψ1 X.zs hst hin hsep) hpos
    (isoR_of hOk hJ hn true) (crdZ_of X true) (coordinates_in_good_part_of_definite X true) hR hDn hUp hB hP).1
  pos := hpos
  theta y := CxData.theta_eV X F.cr (cvOf A F.P0 F.ψ0 F.P1 F.ψ1) (goodSubspaceCoordinateMap F X.zs) hJ hR hDn hUp (coordinates_in_good_part_of_definite X true)
    (evaluationTie_goodPlacement F X hOk) _ y
end CxFacts
end GlobalTheory.Mem.SJ

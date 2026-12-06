-- Prove2me | solution 1 for P2M_GlobalTheory_TautFlag_det_g_adapt__25989a8266ca
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:17:55.082654+00:00
-- url     : https://prove2.me/submissions/4f659a4e-c0fd-453f-9c89-f8b06fb7a016

import Mathlib
import Definitions.hex_09.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalInnerProductLift
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Definitions.hex_b3.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedFirstIsometricDualO1
import Theorems.hex_5c.hex_85.Thm_GlobalTheory_TautFlag_resM_s_eq_ratioOn_smul
import Theorems.hex_87.hex_43.Thm_GlobalTheory_TautFlag_val_detUnit_rankOne_of_eq_smul
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ec.hex_24.Thm_GlobalTheory_HermFrame_IsHermFrame_quot
import Theorems.hex_8c.hex_d5.Thm_GlobalTheory_HermFrame_IsPosFrame_quot
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ProjSpace GlobalTheory.QCoh
open GlobalTheory GlobalTheory.TautFlag
namespace GlobalTheory.TautFlag
theorem _root_.solution (j j' : Fin 2) :
    (VB.det (flag.gr 0) 1).g (adapt₀ j).quot (adapt₀ j').quot = ((O1 ℤ 1).g j j')⁻¹ := by
  refine Units.ext (val_detUnit_rankOne_of_eq_smul _ _ _ _ _ ?_)
  refine (app_resM (VMetric.stepSeq flag 0).g inf_le_right (s j')).symm.trans ?_
  refine (congrArg ((VMetric.stepSeq flag 0).g.app _) (resM_s_eq_ratioOn_smul j j' inf_le_left inf_le_right)).trans ?_
  exact (Scheme.Modules.Hom.app_smul _ _ _).trans
    (congrArg (_ • ·) (app_resM (VMetric.stepSeq flag 0).g inf_le_left (s j)))
end GlobalTheory.TautFlag

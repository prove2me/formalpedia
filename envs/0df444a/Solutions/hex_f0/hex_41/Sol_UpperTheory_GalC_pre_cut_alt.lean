-- Prove2me | solution 1 for UpperTheory.GalC.pre_cut_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:34:52.088486+00:00
-- url     : https://prove2.me/submissions/0b405054-a919-4b06-b8cf-b102e84a6cc1

import Definitions.hex_12.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_FactsOfPre
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_0d.hex_27.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_GaloisPreconditions
import Definitions.hex_c8.hex_26.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_NormChoiceFacts
import Definitions.hex_10.hex_13.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ExistsGood
import Definitions.hex_22.hex_70.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_PartsGive
import Definitions.hex_44.hex_af.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_AdmissibleSevenRestrict
import Definitions.hex_92.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CuspidalGaloisUnramified
import Definitions.hex_0c.hex_60.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SParts
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_DeRhamFamilyAway
import Definitions.hex_32.hex_ff.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_DeRhamPointsWeightJumps
import Definitions.hex_41.hex_8d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_AdmissibleJOfRestricted
import Definitions.hex_55.hex_13.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_PrvG6OfAdmStatement
import Definitions.hex_a0.hex_6b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CFacts
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_26.hex_31.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_weight
import Theorems.hex_7b.hex_42.Thm_GlobalTheory_BridgeAdmDict_main_alt_alt
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_a5.hex_3a.Thm_GlobalTheory_NRows_Inputs_Conclusion1
import Theorems.hex_bc.hex_22.Thm_GlobalTheory_NRows_Inputs_bc
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc
import Theorems.hex_15.hex_5a.Thm_GlobalTheory_NRows_LinkedInputs_Conclusion1
import Theorems.hex_a6.hex_4b.Thm_GlobalTheory_NRows_LinkedInputs_bc
import Theorems.hex_e4.hex_1a.Thm_GlobalTheory_NRows_LinkedInputs_lam
import Theorems.hex_fb.hex_a2.Thm_GlobalTheory_PassOp_main_alt_alt
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_d3.hex_ca.Thm_UpperTheory_GalC_Tr_admissible_cut
import Theorems.hex_7c.hex_94.Thm_UpperTheory_GalC_Tr_admissible_tame_eigenvalues_of_cut
import Theorems.hex_9b.hex_a8.Thm_UpperTheory_GalC_Tr_jointCondition_restrictToPoints
import Theorems.hex_36.hex_f5.Thm_UpperTheory_GalC_Tr_large_cut
import Theorems.hex_5a.hex_4c.Thm_UpperTheory_GalC_Tr_pointsAdmissible_restrictToPoints
import Theorems.hex_63.hex_85.Thm_UpperTheory_GalC_Tr_rhoBar_cut
import Theorems.hex_9b.hex_33.Thm_UpperTheory_GalC_Tr_rs_cut_of_good_aux41
import Theorems.hex_74.hex_f1.Thm_UpperTheory_GalC_nct_cut
import Theorems.hex_a4.hex_f9.Thm_UpperTheory_GalS_Parts_main_alt_alt
import Theorems.hex_c6.hex_19.Thm_UpperTheory_GalS_g3p


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open UpperTheory UpperTheory.GalC
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory Tr
variable {D : D7}
set_option maxHeartbeats 1000000
namespace UpperTheory.GalC
theorem _root_.solution {c : CutD D} (hc : c.Good) {x : NChoice D} (h : _root_.UpperTheory.GalC.GaloisPreconditions D x) : _root_.UpperTheory.GalC.GaloisPreconditions (cut D c) (nchCut c x) :=
  have R := _root_.UpperTheory.GalC.Tr.rs_cut_of_good_aux41 hc h.Conclusion1.1 h.what₂
  have A := _root_.UpperTheory.GalC.Tr.admissible_cut (c := c) h.adm
  have lam : GlobalTheory.NRows.LamUsed (cut D c) := h.lam
  { what₂ := R
    adm := A
    Conclusion1 := _root_.UpperTheory.GalS.Parts.main_alt_alt _ A.1 R.a.tieLab R.b.rowSize R.a.hecke lam.loc R.b.thetaOne R.a.g4p
    z := pointsAdmissible_restrictToPoints hc h.z
    rhoBar := rhoBar_cut h.rhoBar
    g3p := _root_.UpperTheory.GalC.Tr.admissible_tame_eigenvalues_of_cut h.g3p
    weight := fun i => h.weight i.1
    block := fun i => h.block i.1
    muUnr := fun i => h.muUnr i.1
    depthG := fun i => h.depthG i.1
    bc := h.bc
    lam := lam
    c2 := jointCondition_restrictToPoints h.c2
    large := large_cut h.large
    nct := nct_cut c h.nct
    trip := fun a => h.trip a.1
    same := fun a => h.same a.1
    good := h.good }
end UpperTheory.GalC

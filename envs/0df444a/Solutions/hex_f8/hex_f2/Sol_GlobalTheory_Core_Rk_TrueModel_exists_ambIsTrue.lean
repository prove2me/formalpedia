-- Prove2me | solution 1 for GlobalTheory.Core.Rk.TrueModel.exists_ambIsTrue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:00:24.639056+00:00
-- url     : https://prove2.me/submissions/9caff109-2008-4e74-937e-67989a2f75f2

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BuiltCols
import Definitions.hex_d1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingOfIsFormsOf
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_89.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvLgCanonical
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_a5.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsRowValNeZero
import Definitions.hex_6b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivHermitianFrameNormAtComplexPlaceStatement
import Definitions.hex_60.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroColumnsClassSumFormPosDefStatement
import Definitions.hex_e4.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRowsPrescribedUnitaryFormsStandInsStatement
import Definitions.hex_3d.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralFormsHermLatticeGoodAndComplexBasis
import Definitions.hex_a4.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDivStageStandIn
import Definitions.hex_3c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitsOrderOfEq
import Definitions.hex_d7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsCombOfMemClosureFinset
import Definitions.hex_d4.hex_da.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSStageUnconditional
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharConj
import Definitions.hex_b9.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AmbIsTrueOfAmbTrue
import Theorems.hex_3b.hex_37.Thm_GlobalTheory_Core_Rk_TrueModel_rowsDef_ex
import Theorems.hex_45.hex_bc.Thm_GlobalTheory_Core_Rk_TrueModel_ambTrue_ex
import Theorems.hex_43.hex_00.Thm_GlobalTheory_Core_Rk_TrueModel_exists_choices
import Theorems.hex_93.hex_08.Thm_GlobalTheory_Core_Rk_TrueModel_isRowEmb_rowJ
import Theorems.hex_64.hex_df.Thm_GlobalTheory_Core_Rk_TrueModel_exists_isPerTrue
import Theorems.hex_b6.hex_61.Thm_GlobalTheory_Core_Rk_TrueModel_ambIsTrue_of_ambTrue
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_5e.hex_f3.Thm_GlobalTheory_MemN_exists_nStage_tameChi
import Theorems.hex_54.hex_45.Thm_GlobalTheory_Mem_Col2_TrueColsTest_ipC_herm
import Theorems.hex_dc.hex_77.Thm_GlobalTheory_Mem_Col2_TrueColsTest_ipC_pos
import Theorems.hex_8a.hex_d5.Thm_GlobalTheory_Mem_Col2_TrueColsTest_laws
import Theorems.hex_00.hex_4b.Thm_GlobalTheory_Mem_Df_exists_divStage_standIn
import Theorems.hex_55.hex_3c.Thm_GlobalTheory_Mem_FieldsLaws_fields_ok
import Theorems.hex_1e.hex_53.Thm_GlobalTheory_Mem_GJInhab_nonempty_stage
import Theorems.hex_30.hex_51.Thm_GlobalTheory_Mem_SStageInhab_nonempty_sStage
import Theorems.hex_2d.hex_a7.Thm_GlobalTheory_Mem_StagesInhab_ipC_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Df
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.TrueModel
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws)
namespace GlobalTheory.Core.Rk.TrueModel
theorem _root_.solution : ∃ (B : Base) (X : PreX B.toPre) (I : TC B X) (l : I.Laws) (Z : TC.Later B (I.cols l))
    (A : AmbForm (I.rec7 l Z) (RowSide.sharp (I.rec7 l Z))), I.Ok ∧ TC.Pins B X ∧ I.IsTw ∧ ColIn.JetsIn I ∧ BuiltCols (I.rec7 l Z) ∧
      AmbIsTrue I l Z A ∧ ∀ u, ∃ j e, IsRowEmb I l u j ∧ IsPerTrue I l u j e := by
  obtain ⟨B, X, I, hL, h, hP, hT, hJ⟩ := exists_choices
  have l := TrueColsTest.laws h
  have hX := GlobalTheory.Mem.FieldsLaws.fields_ok B
  obtain ⟨R⟩ := rowsDef_ex I h hP l hX
  obtain ⟨Del, letter, hD, hinj, gap, hu⟩ := hL
  obtain ⟨V, -⟩ := exists_divStage_standIn B _ R.W R.std 0
  obtain ⟨N, -⟩ := GlobalTheory.MemN.exists_nStage_tameChi B _ R.W R.std
  obtain ⟨S⟩ := SStageInhab.nonempty_sStage B _ R.W Del hD gap letter hinj hu
    (fun u x _ y _ => TrueColsTest.ipC_herm l u x y) (fun u x hx h => TrueColsTest.ipC_pos l u x hx h)
    (by rw [R.std.drows]; exact Nat.zero_le _)
  obtain ⟨G⟩ := GJInhab.nonempty_stage B (I.cols l)
  obtain ⟨A, hA⟩ := ambTrue_ex I h hP l hX ⟨R.W, V, S, N, G⟩ R.e R.tru
  exact ⟨B, X, I, l, ⟨R.W, V, S, N, G⟩, A, h, hP, hT, hJ, ⟨B, X, I, l, _, h, hP, hT, hJ, rfl⟩,
    ambIsTrue_of_ambTrue I l _ R.e R.tru A hA, fun u => (exists_isPerTrue I l h u).elim fun e he =>
      ⟨_, e, isRowEmb_rowJ I l h u, he⟩⟩
end GlobalTheory.Core.Rk.TrueModel

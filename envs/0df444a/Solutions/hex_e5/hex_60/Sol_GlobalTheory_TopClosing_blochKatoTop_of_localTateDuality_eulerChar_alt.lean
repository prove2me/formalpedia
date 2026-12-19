-- Prove2me | solution 1 for GlobalTheory.TopClosing.blochKatoTop_of_localTateDuality_eulerChar_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T08:07:00.57872+00:00
-- url     : https://prove2.me/submissions/15f2e7eb-adc3-47e0-a280-210ea899d757

import Mathlib
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_ca.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExtensionClauses
import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_HerrClassFieldOfNorms
import Definitions.hex_e1.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedLatticeCohomologyTheoremTOP
import Definitions.hex_de.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLatticeOfPowMem
import Definitions.hex_20.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtensionRuleStmt
import Definitions.hex_f6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalEqZeroOfDiag
import Definitions.hex_cd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineAndDecompletion
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrPartAEveryRecord
import Definitions.hex_3b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeLaterClausesHoldStatement
import Definitions.hex_57.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantsStatementHoldsStatement
import Definitions.hex_0d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFullFaithfulExactPsiStatement
import Definitions.hex_4e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoDimensionSaturationUnramified
import Definitions.hex_7d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineCharactersGivenJumpsUnramifiedTwistsStatement
import Definitions.hex_24.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrysLitAll
import Definitions.hex_4d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoTopOfLocalTateDualityEulerChar
import Theorems.hex_49.hex_f7.Thm_Formalism_MainNotions_InvariantsGenerators_herr_lattice_of_fon
import Theorems.hex_be.hex_fc.Thm_Formalism_MainNotions_InvariantsGenerators_herr_lattice_rest_iff
import Theorems.hex_c1.hex_87.Thm_Formalism_MainNotions_tableLineDegreeTwo_ainf_clauses_of_theorem
import Theorems.hex_aa.hex_e9.Thm_GlobalTheory_CrysFormalism_crysLit_all
import Theorems.hex_bd.hex_31.Thm_GlobalTheory_Decompl_fontaine_and_decompletion
import Theorems.hex_f4.hex_6c.Thm_GlobalTheory_EtaleSub_exists_lattice_of_pow_mem
import Theorems.hex_6d.hex_da.Thm_GlobalTheory_ExtDict_extension_rule
import Theorems.hex_ae.hex_fa.Thm_GlobalTheory_FiltrationJumpMultiplicity_blochKato_dimension_saturation_unramified
import Theorems.hex_ec.hex_be.Thm_GlobalTheory_HerrFull_herr_part_a_every_record
import Theorems.hex_17.hex_ae.Thm_GlobalTheory_SenMult_stmtSen
import Theorems.hex_28.hex_99.Thm_GlobalTheory_T_crystalline_characters_given_jumps_unramified_twists
import Theorems.hex_6b.hex_ce.Thm_GlobalTheory_T_fontaine_fullFaithful_exact_psi
import Theorems.hex_1c.hex_5d.Thm_GlobalTheory_T_invariants_statement_holds
import Theorems.hex_69.hex_68.Thm_GlobalTheory_T_wachLattice_laterClauses_hold
import Theorems.hex_69.hex_5e.Thm_GlobalTheory_TopBridge_twistedLatticeCohomology_theoremTOP
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.TopClosing
namespace GlobalTheory.TopClosing
theorem _root_.solution : GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK →
    Formalism.GaloisCohomology.LocalEulerCharK → ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F), tableLineDegreeTwo.aux₃ D HW F := by
  intro _ hdual heul D HW F Cm
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, -, hE⟩ :
      Formalism.MainNotions.DeltaInvariantLattices.DeltaInvariantNormBound D HW F Cm := GlobalTheory.T.wachLattice_laterClauses_hold D HW F Cm
  obtain ⟨a23, a24⟩ := tableLineDegreeTwo.ainf_clauses_of_theorem D HW F hE
  have hA : Formalism.MainNotions.LocalSituation.ClassMapInjectiveBijectiveNorms D HW F := GlobalTheory.HerrFull.herr_part_a_every_record D HW F
  have hFN : Formalism.MainNotions.HerrComplexNaturality.FN D HW F := GlobalTheory.Decompl.fontaine_and_decompletion D HW F
  have a16 : tableLineDegreeTwo.adm16 D HW F :=
    Formalism.MainNotions.InvariantsGenerators.herr_lattice_of_fon D HW F ⟨hA, GlobalTheory.T.invariants_statement_holds D HW F hFN, GlobalTheory.T.fontaine_fullFaithful_exact_psi D HW F⟩
  have a17 : tableLineDegreeTwo.adm17 D HW F :=
    (Formalism.MainNotions.InvariantsGenerators.herr_lattice_rest_iff D HW F).2
      ⟨GlobalTheory.EtaleSub.exists_lattice_of_pow_mem D HW F, GlobalTheory.ExtDict.extension_rule D HW F⟩
  have a21 : tableLineDegreeTwo.adm21 D HW F := GlobalTheory.SenMult.stmtSen D HW F Cm ⟨a2, a4, a5, a9, a11⟩
  exact GlobalTheory.TopBridge.twistedLatticeCohomology_theoremTOP D HW F Cm
    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, ⟨hdual, heul⟩,
      GlobalTheory.FiltrationJumpMultiplicity.blochKato_dimension_saturation_unramified D, GlobalTheory.T.crystalline_characters_given_jumps_unramified_twists D HW F, a21, GlobalTheory.CrysFormalism.crysLit_all D, a23, a24⟩
end GlobalTheory.TopClosing

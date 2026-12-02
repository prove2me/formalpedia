-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.Asm.lemGB_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T13:52:40.581076+00:00
-- url     : https://prove2.me/submissions/40555ccb-be8a-4c5f-8f0b-e246e770b352

import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_38.hex_55.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RhoLiftOf
import Definitions.hex_9b.hex_26.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_FrobeniusSqBoundOfLocal
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Definitions.hex_fa.hex_a2.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalClauseOfFrobeniusHyps
import Definitions.hex_30.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LengthBoundOfHypotheses
import Definitions.hex_4b.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSeriesDeltaZero
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_eb.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_PtTransRec
import Definitions.hex_74.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSZeroSplit
import Definitions.hex_b1.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentMemInvariantsLetter
import Definitions.hex_d5.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowerCongruenceOfAdmitted
import Definitions.hex_53.hex_8a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteMax
import Definitions.hex_95.hex_9e.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerClauseOfAdmitted
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_ea.hex_cd.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalClauseOfGammaLemmas
import Definitions.hex_fb.hex_91.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftRingOfUniformizerClause
import Definitions.hex_00.hex_5f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QPowSmulFrobeniusMem
import Definitions.hex_93.hex_3b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemGA0ConvVanish
import Definitions.hex_e9.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqUniformizerMulOfConstantCoeffZero
import Definitions.hex_f0.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsAdicCompleteOfLe
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Definitions.hex_3c.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsFracOL
import Definitions.hex_64.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LetterConditionGlobal
import Definitions.hex_39.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerClauseOfAdmittedAlt
import Definitions.hex_74.hex_22.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusLiftLemmasOfAdmitted
import Theorems.hex_18.hex_1e.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Asm_gamma_sub_one_in_coordinates
import Theorems.hex_35.hex_90.Thm_Formalism_MainNotions_CrystallineLiftingInputs_RToolNum_holds
import Theorems.hex_0d.hex_a9.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_level_clause_of_admitted_statements
import Theorems.hex_ad.hex_ce.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_gamma_lemma_of_crystalline
import Theorems.hex_12.hex_6e.Thm_Formalism_MainNotions_LiftingTheory_lattice_clause_every_situation
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p
import Theorems.hex_ed.hex_b0.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_refine
import Theorems.hex_d1.hex_10.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_lemGB_of
import Theorems.hex_3c.hex_31.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_lemmaGD_cc
import Theorems.hex_69.hex_74.Thm_Formalism_MainNotions_UnusedSlot80_Split2_isUnit_pred
import Theorems.hex_e5.hex_35.Thm_Formalism_MainNotions_WachCoordinates_Br_gamma_sub_one_in_coordinates


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Asm
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
variable (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
variable {CR CA CB CK : ℝ}
namespace Formalism.MainNotions.RamifiedCoefficientChains.Asm
theorem _root_.solution (hA : admitted D HW F Cm CR CA CB CK) (h23 : Formalism.MainNotions.LiftingTheory.adm23 D HW F)
    (hC4 : Formalism.MainNotions.N.LetterConditionGlobal D HW F) (l : ℕ) [Fact l.Prime] (K LL : Loc.FinExt l)
    (hg : Loc.Good K 1 LL) [NeZero (Module.finrank ℚ_[l] ↥(Loc.K0 K))] :
    LemGB ((HW l).W K 1 LL hg) := by
  have hQ := Formalism.MainNotions.CrystallineLiftingInputs.Tools.level_clause_of_admitted_statements D HW F Cm hA h23 l K LL hg
  have h9 := (hA.1 l K 1 LL hg).2.2.2.2.2.2.2.2.1
  refine lemGB_of _ hQ (fun hCA => Formalism.MainNotions.CrystallineLiftingInputs.RToolNum_holds (D.loc l) (HW l) K LL hg hCA)
    (hC4 l K 1 LL hg) h9 (Formalism.MainNotions.LiftingTheory.lattice_clause_every_situation D HW F l K 1 LL hg)
    (fun _ => lemmaGD_cc (HW l) hg) (fun _ => ?_)
    (Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.gamma_lemma_of_crystalline D HW F (gamma_sub_one_in_coordinates D HW F Cm hA) l K LL hg)
  rw [(D.loc l).PD_p K]
  exact Formalism.MainNotions.UnusedSlot80.Split2.isUnit_pred l LL
end Formalism.MainNotions.RamifiedCoefficientChains.Asm

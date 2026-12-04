-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.Asm.lemGA_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:31:18.990104+00:00
-- url     : https://prove2.me/submissions/6365707a-8c40-4840-b98e-7ae72e6f42a4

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
import Theorems.hex_7d.hex_75.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Asm_caseA_loc
import Theorems.hex_59.hex_0d.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Asm_laurent_clause_of_admitted
import Theorems.hex_18.hex_1e.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Asm_gamma_sub_one_in_coordinates
import Theorems.hex_b7.hex_f2.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Asm_truncation_clause_of_admitted
import Theorems.hex_e0.hex_ff.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_frobenius_power_congruence_of_admitted
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p
import Theorems.hex_fc.hex_9e.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_expRing_of
import Theorems.hex_52.hex_4c.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_expRules_of
import Theorems.hex_f9.hex_aa.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_gam_of_tie
import Theorems.hex_5a.hex_7e.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_jumps_in_letter_of_crystalline
import Theorems.hex_77.hex_10.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_lemGA0_of_tools
import Theorems.hex_f8.hex_46.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_lemGA_la_of_adm
import Theorems.hex_4b.hex_7c.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_lemGA_of_pieces
import Theorems.hex_5e.hex_f9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_lemGA_x_of
import Theorems.hex_8d.hex_ab.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_liftRing_of_uniformizer_clause
import Theorems.hex_b6.hex_0f.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_basTool_of
import Theorems.hex_4b.hex_d4.Thm_Formalism_MainNotions_UnusedSlot80_BCF_isFrac_OL
import Theorems.hex_c7.hex_ee.Thm_Formalism_MainNotions_UnusedSlot80_levCoeff_of_pt
import Theorems.hex_47.hex_36.Thm_Formalism_MainNotions_UnusedSlot80_points_exist_of_ring_condition
import Theorems.hex_70.hex_5d.Thm_Formalism_MainNotions_UnusedSlot80_ring_condition_uniformizer_polynomial
import Theorems.hex_e5.hex_35.Thm_Formalism_MainNotions_WachCoordinates_Br_gamma_sub_one_in_coordinates
import Theorems.hex_0c.hex_cc.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_expCrit_D__1435a3ac7a5d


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
set_option maxHeartbeats 1600000
namespace Formalism.MainNotions.RamifiedCoefficientChains.Asm
theorem _root_.solution (hA : admitted D HW F Cm CR CA CB CK) (l : ℕ) [Fact l.Prime] (K LL : Loc.FinExt l)
    (hg : Loc.Good K 1 LL) [NeZero (Module.finrank ℚ_[l] ↥(Loc.K0 K))] :
    LemGA ((HW l).W K 1 LL hg) := by
  have h9 := (hA.1 l K 1 LL hg).2.2.2.2.2.2.2.2.1
  have h5 := (hA.1 l K 1 LL hg).2.2.2.2.1
  have hT2 := ((truncation_clause_of_admitted D HW F Cm hA).2 l K LL hg).2
  have hTH := Formalism.MainNotions.CrystallineLiftingInputs.Tools.frobenius_power_congruence_of_admitted D HW F Cm hA l K LL hg
  obtain ⟨hE, hC, hQ⟩ := hA.2.2.2.2.2.2.2.2.2.2.1 l K LL
  have hP9 := gamma_sub_one_in_coordinates D HW F Cm hA
  have hLev := Formalism.MainNotions.UnusedSlot80.levCoeff_of_pt D HW F Cm (laurent_clause_of_admitted D HW F Cm hA) (Formalism.MainNotions.UnusedSlot80.points_exist_of_ring_condition D HW F hP9)
  have hB : ∀ (l : ℕ) [Fact l.Prime] (K LL : Loc.FinExt l) (hg : Loc.Good K 1 LL)
      [NeZero (Module.finrank ℚ_[l] ↥(Loc.K0 K))], Formalism.MainNotions.RamifiedCoefficientChains.Sh.BasTool ((HW l).W K 1 LL hg) := by
    intro l _ K LL hg _
    haveI : IsFractionRing ↥(OL LL) ↥LL.1 := Formalism.MainNotions.UnusedSlot80.BCF.isFrac_OL LL
    exact Formalism.MainNotions.RamifiedCoefficientChains.Sh.basTool_of _ (hA.1 l K 1 LL hg).2.2.2.2.2.2.2.2.1
  have hEC := Formalism.MainNotions.N.Pv.LocalLengthBound.expCrit_D' D HW F Cm CR CA CB CK hA hLev hB
  have hCT := ((Cm l).C K 1 LL hg).tie
  intro d T₁ T₂ F' b S η m hS
  have hCA := hS.1
  have hl11 : 11 ≤ ((D.loc l).PD K).p := hS.2.1
  rw [(D.loc l).PD_p K] at hl11
  have hrec : Loc.CaseA K LL := caseA_loc D HW hg hCA
  have hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP ((HW l).W K 1 LL hg) :=
    Formalism.MainNotions.UnusedSlot80.ring_condition_uniformizer_polynomial D HW F hP9 l K LL hrec
  obtain ⟨hGN, hGA⟩ := Formalism.MainNotions.N.Pv.LocalLengthBound.gam_of_tie ((HW l).W K 1 LL hg) hCA.2.1 hCT
  have hER : Formalism.MainNotions.RamifiedCoefficientChains.Sh.ExpRing ((HW l).W K 1 LL hg) :=
    Formalism.MainNotions.N.Pv.LocalLengthBound.expRing_of ((HW l).W K 1 LL hg) hR
  have h4L : Formalism.MainNotions.WachCoordinates.LevelMapHodgeFiltration ((HW l).W K 1 LL hg) := hLev l K LL hrec (by omega)
  have hEU : Formalism.MainNotions.RamifiedCoefficientChains.Sh.ExpRules ((HW l).W K 1 LL hg) :=
    Formalism.MainNotions.N.Pv.LocalLengthBound.expRules_of ((HW l).W K 1 LL hg) h4L hGN hGA
  have hla : LemGA_la ((HW l).W K 1 LL hg) :=
    lemGA_la_of_adm ((HW l).W K 1 LL hg) hT2 h9 h5 hE hC hQ
  have hlR : Formalism.MainNotions.LiftingTheory.lifta_Ring ((HW l).W K 1 LL hg) :=
    liftRing_of_uniformizer_clause ((HW l).W K 1 LL hg) h9 hCA T₂ hS.2.2.2.2.2.1.2.1
  have hx : GammaActionLemma ((HW l).W K 1 LL hg) :=
    lemGA_x_of ((HW l).W K 1 LL hg) hER hEU (hEC l K LL hrec (by omega)) hTH h9 h5 hlR
      (jumps_in_letter_of_crystalline ((HW l).W K 1 LL hg) hE hC hQ)
  have h0 : LemGA_0 ((HW l).W K 1 LL hg) := lemGA0_of_tools ((HW l).W K 1 LL hg) hCT hTH h9
  exact lemGA_of_pieces ((HW l).W K 1 LL hg) hla hx h0 d T₁ T₂ F' b S η m hS
end Formalism.MainNotions.RamifiedCoefficientChains.Asm

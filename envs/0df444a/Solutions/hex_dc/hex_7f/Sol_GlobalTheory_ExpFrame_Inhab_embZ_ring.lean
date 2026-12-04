-- Prove2me | solution 1 for GlobalTheory.ExpFrame.Inhab.embZ_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:46:16.24434+00:00
-- url     : https://prove2.me/submissions/dbffe787-2a13-45e8-b0f8-dfd1608f712a

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_2a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapExists
import Definitions.hex_05.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JKInvOfTriv
import Definitions.hex_cf.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameOkEig
import Definitions.hex_65.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwoClassFrameHasLevelSetting
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_39.hex_03.Thm_Formalism_GradedWeylDivisibility_one_mem_dualWeyl
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_35.hex_c7.Thm_GlobalTheory_ExpFrame_GLInhab_grp_oneVec
import Theorems.hex_82.hex_c3.Thm_GlobalTheory_ExpFrame_GLInhab_oneVec_ne_zero
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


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
open NumberField IsDedekindDomain TensorProduct
open Formalism.CohomologicalDescent.DepthNonnegative Formalism.L2.DIV Formalism.ConjugateSelfDual Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
open GlobalTheory.ExpFrame.GLInhab (oneVec oneVec_ne_zero grp_oneVec one_mem_dualWeyl)
open GlobalTheory GlobalTheory.ExpFrame GlobalTheory.ExpFrame.Inhab
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.ExpFrame.Inhab
theorem _root_.solution : Function.Injective (embZ l) ∧ ∃ L : IntermediateField ℚ_[l] (PadicAlgCl l), FiniteDimensional ℚ_[l] L ∧
    Set.range (embZ l) = {x | x ∈ L ∧ ‖x‖ ≤ 1} := by
  refine ⟨(algebraMap ℚ_[l] (PadicAlgCl l)).injective.comp Subtype.val_injective, ⊥, inferInstance, ?_⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨IntermediateField.mem_bot.2 ⟨(y : ℚ_[l]), rfl⟩, ?_⟩
    show ‖algebraMap ℚ_[l] (PadicAlgCl l) (y : ℚ_[l])‖ ≤ 1
    rw [norm_algebraMap']
    exact y.2
  · rintro ⟨hx, hn⟩
    obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.1 hx
    rw [norm_algebraMap'] at hn
    exact ⟨⟨y, hn⟩, rfl⟩
end GlobalTheory.ExpFrame.Inhab

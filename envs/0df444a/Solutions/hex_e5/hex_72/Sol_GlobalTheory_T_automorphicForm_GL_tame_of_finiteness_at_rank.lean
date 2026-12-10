-- Prove2me | solution 1 for GlobalTheory.T.automorphicForm_GL_tame_of_finiteness_at_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T14:18:35.557372+00:00
-- url     : https://prove2.me/submissions/95f19dab-6d4c-4baa-85a9-9a0ce14e0b82

import Mathlib
import Definitions.hex_1e.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormGLTameOfFinitenessAtRank
import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrowthOfTame
import Definitions.hex_76.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormGLTameOfFinitenessAtRankStatement
import Theorems.hex_48.hex_4a.Thm_GlobalTheory_AutGrowth_RankLocal_tame_of_autForm_rank
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (n : ℕ), (∀ (L' : Subgroup (GL (Fin n) (Af E))), IsOpen (L' : Set (GL (Fin n) (Af E))) → ∀ W' : Submodule ℂ (Kinf E n → ℂ), FiniteDimensional ℂ W' → ∀ X' : Set (Module.End ℂ (Sm E n) → ℂ), X'.Finite → ∀ N' : ℕ, FiniteDimensional ℂ (Submodule.span ℂ (GlobalTheory.HCF.formsGL E n L' W' X' N'))) → ∀ φ : Sm E n, IsAutForm φ → φ ∈ GlobalTheory.AutGrowth.tame E n := by
  first | exact @GlobalTheory.AutGrowth.RankLocal.tame_of_autForm_rank | exact GlobalTheory.AutGrowth.RankLocal.tame_of_autForm_rank | (intros; apply GlobalTheory.AutGrowth.RankLocal.tame_of_autForm_rank <;> assumption)
end _root_.GlobalTheory.T

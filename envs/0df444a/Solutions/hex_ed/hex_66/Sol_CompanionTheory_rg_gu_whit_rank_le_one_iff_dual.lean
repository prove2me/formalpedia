-- Prove2me | solution 1 for CompanionTheory.rg.gu.whit.rank_le_one_iff_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:05:29.168767+00:00
-- url     : https://prove2.me/submissions/23addba6-290c-41d8-a0f0-2e749b817a66

import Mathlib
import Definitions.hex_91.hex_f9.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_CuspGenericWhittaker_CuspGeneric
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_71.hex_e3.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_WhittakerModels_RankDual
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a1.hex_66.Thm_GlobalTheory_JHMult_Step_not_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Module
open CompanionTheory CompanionTheory.rg CompanionTheory.rg.gu CompanionTheory.rg.gu.whit
namespace CompanionTheory.rg.gu.whit
theorem _root_.solution (W : Type) [AddCommGroup W] [Module ℂ W] :
    Module.rank ℂ W ≤ 1 ↔ Module.rank ℂ (Module.Dual ℂ W) ≤ 1 := by
  by_cases hf : Module.Finite ℂ W
  · rw [Module.dual_rank_eq, Cardinal.lift_id]
  · have h0 : Cardinal.aleph0 ≤ Module.rank ℂ W := not_lt.1 (fun h => hf (rank_lt_aleph0_iff.1 h))
    have h1 := rank_lt_rank_dual h0
    constructor
    · intro h
      exact absurd (h0.trans h) (not_le.2 Cardinal.one_lt_aleph0)
    · intro h
      exact absurd ((h0.trans h1.le).trans h) (not_le.2 Cardinal.one_lt_aleph0)
end CompanionTheory.rg.gu.whit

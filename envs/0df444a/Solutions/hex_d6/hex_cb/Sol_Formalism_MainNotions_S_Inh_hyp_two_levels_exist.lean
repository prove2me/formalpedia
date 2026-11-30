-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.hyp_two_levels_exist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:40:33.261452+00:00
-- url     : https://prove2.me/submissions/371fd92b-f94a-4137-9d68-10fbb330b505

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_ca.hex_40.Thm_Formalism_MainNotions_S_Inh_character_power_is_hc_type_U1
import Theorems.hex_40.hex_6c.Thm_Formalism_MainNotions_S_Inh_cut_condition_zero_four
import Theorems.hex_cd.hex_d5.Thm_Formalism_MainNotions_S_Inh_hyp_rank_one_level
import Theorems.hex_52.hex_1c.Thm_Formalism_MainNotions_S_Inh_level_from_reps_hyp_restrict_down

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (r : ℕ) : ∃ (Lt : Lev) (u u' : Fin (Lt.k0 + 1) → ℝ) (I : Set ℝ) (hr : Lt.r + 0 = Lt.r),
    Lt.r = r ∧ HypC Lt u u' I ∧ HypC (Lt.down Lt.r 0 hr) u u' I :=
  ⟨rankOneLevel r 0 4, _, _, _, rfl, rfl, hyp_rank_one_level r,
    level_from_reps_hyp_restrict_down 0 r ℂ ℂ _ _ _ _ _ (character_power_is_hc_type_U1 0) (character_power_is_hc_type_U1 4) (fun _ => ⟨-4, by norm_num⟩) cut_condition_zero_four
      ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩ r 0 rfl⟩
end Formalism.MainNotions.S.Inh

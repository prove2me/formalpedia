-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.hyp_rank_one_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:37:55.83932+00:00
-- url     : https://prove2.me/submissions/6846af91-addf-40bf-9fba-f9df17162429

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_f8.hex_7a.Thm_Formalism_MainNotions_S_Inh_level_from_representations_standard
import Theorems.hex_a6.hex_56.Thm_Formalism_MainNotions_S_Inh_level_from_reps_harish_chandra
import Theorems.hex_ca.hex_40.Thm_Formalism_MainNotions_S_Inh_character_power_is_hc_type_U1
import Theorems.hex_40.hex_6c.Thm_Formalism_MainNotions_S_Inh_cut_condition_zero_four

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
theorem _root_.solution (r : ℕ) :
    HypC (rankOneLevel r 0 4) (fun _ => ((0 : ℕ) : ℝ)) (fun _ => ((4 : ℕ) : ℝ)) (Set.Icc (-2) (-2)) :=
  ⟨level_from_representations_standard _ _ _ _ _ _, level_from_reps_harish_chandra 0 r ℂ ℂ _ _ _ _ (character_power_is_hc_type_U1 0) (character_power_is_hc_type_U1 4) (fun _ => ⟨-4, by norm_num⟩), cut_condition_zero_four,
    ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩⟩
end Formalism.MainNotions.S.Inh

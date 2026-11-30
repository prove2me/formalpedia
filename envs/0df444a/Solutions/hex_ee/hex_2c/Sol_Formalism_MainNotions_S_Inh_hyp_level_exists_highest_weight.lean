-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.hyp_level_exists_highest_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:40:25.255983+00:00
-- url     : https://prove2.me/submissions/6acdd4db-1c34-4884-9979-abd8733c9117

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_54.hex_91.Thm_Formalism_MainNotions_S_Inh_hyp_level_of_highest_weight
import Theorems.hex_16.hex_0d.Thm_Formalism_MainNotions_S_Inh_hc_parameters_interlacing_exist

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
theorem _root_.solution (k0 r : ℕ) (h : HighestWeightTheoremUnitary (k0 + 1)) :
    ∃ (L : Lev) (u u' : Fin (L.k0 + 1) → ℝ) (I : Set ℝ), L.k0 = k0 ∧ L.r = r ∧ HypC L u u' I := by
  obtain ⟨u, u', I, hu, hu', hint, hI, hρ⟩ := hc_parameters_interlacing_exist k0
  obtain ⟨L, hk, hr, H⟩ := hyp_level_of_highest_weight k0 r u u' I (h u hu) (h u' hu') hint hI hρ
  exact ⟨L, _, _, I, hk, hr, H⟩
end Formalism.MainNotions.S.Inh

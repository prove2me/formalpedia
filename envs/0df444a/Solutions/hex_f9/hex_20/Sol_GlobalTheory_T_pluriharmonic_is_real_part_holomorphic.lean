-- Prove2me | solution 1 for GlobalTheory.T.pluriharmonic_is_real_part_holomorphic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:20:37.326512+00:00
-- url     : https://prove2.me/submissions/7c3cd615-4ebf-4a6f-8e4d-aeca8f39478d

import Mathlib
import Definitions.hex_84.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicIsRealPartHolomorphic
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_6c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicIsRealPartHolomorphicStatement
import Theorems.hex_ff.hex_9c.Thm_GlobalTheory_exists_differentiableOn_re_eq_of_ddc_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set (Pt E g)} (u : Pt E g → ℝ), IsOpen U → SimplyConnectedSpace U → ContDiffOn ℝ ∞ u U → (∀ P ∈ U, ∀ v w : Pt E g, ddc u P v w = 0) → ∃ F : Pt E g → ℂ, DifferentiableOn ℂ F U ∧ ∀ P ∈ U, (F P).re = u P := by
  first | exact @GlobalTheory.exists_differentiableOn_re_eq_of_ddc_eq_zero | exact GlobalTheory.exists_differentiableOn_re_eq_of_ddc_eq_zero | (intros; apply GlobalTheory.exists_differentiableOn_re_eq_of_ddc_eq_zero <;> assumption)
end _root_.GlobalTheory.T

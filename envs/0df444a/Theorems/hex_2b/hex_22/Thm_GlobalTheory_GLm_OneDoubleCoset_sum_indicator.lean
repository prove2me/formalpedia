-- Prove2me | Theorems.hex_2b.hex_22.Thm_GlobalTheory_GLm_OneDoubleCoset_sum_indicator
-- name    : GlobalTheory.GLm.OneDoubleCoset.sum_indicator
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:15:52.684612+00:00
-- url     : https://prove2.me/theorems/2b22a8af-f665-42fe-897c-a55097a267b7
-- title:
--   One Double Coset: sum indicator
-- statement:
--   The One Double Coset construction uses the sum indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotypicTraceEqOfOneDoubleCoset.lean#L49-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotypicTraceEqOfOneDoubleCoset.lean#L49-L62

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_5b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotypicTraceEqOfOneDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.OneDoubleCoset
variable {G : Type} [Group G] [Fintype G]

theorem GlobalTheory.GLm.OneDoubleCoset.sum_indicator (H₁ H₂ : Subgroup G) :
    ∑ b : H₂, (if (b : G) ∈ H₁ then (1 : ℂ) else 0) =
      ((Finset.univ.filter fun g : G => g ∈ H₁ ∧ g ∈ H₂).card : ℂ) := by sorry

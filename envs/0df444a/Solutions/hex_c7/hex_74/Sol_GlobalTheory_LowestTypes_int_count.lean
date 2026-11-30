-- Prove2me | solution 1 for GlobalTheory.LowestTypes.int_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:40:34.330984+00:00
-- url     : https://prove2.me/submissions/7e9905f0-03f8-40d0-842b-2e260528b667

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_b2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitary
import Theorems.hex_7e.hex_c9.Thm_GlobalTheory_LowestTypes_below_nat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.LowestTypes
namespace GlobalTheory.LowestTypes
theorem _root_.solution (l m : List ℚ) {θ v c : ℚ} (h : ∃ k : ℤ, v = θ + k) (hc : ∃ k : ℤ, θ + c = k) :
    ∃ k : ℤ, v + below m v - below l v + c = k := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨j, hj⟩ := hc
  obtain ⟨a, ha, -⟩ := below_nat l v
  obtain ⟨b, hb, -⟩ := below_nat m v
  exact ⟨k + j + b - a, by rw [ha, hb]; push_cast; linarith⟩
end GlobalTheory.LowestTypes

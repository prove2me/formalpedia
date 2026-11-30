-- Prove2me | solution 1 for GlobalTheory.T.log_height_bound_from_inequality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:21:56.517641+00:00
-- url     : https://prove2.me/submissions/18fefbb1-f1b3-4e53-9887-11ee497aa9f8

import Mathlib
import Definitions.hex_5a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogHeightBoundFromInequality
import Definitions.hex_dc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogHeightBoundFromInequalityStatement
import Theorems.hex_b8.hex_5e.Thm_GlobalTheory_lieSlope_numerical_end


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) (C' : ℝ), 0 ≤ C' → ∃ C : ℝ, ∀ h s : ℝ, 0 ≤ h → (∀ n' : ℕ, 2 ≤ n' → Even n' → ((n' : ℝ) + 1) * (-h / 2 - (g / 4) * Real.log (2 * Real.pi)) ≤ -((n' : ℝ) * (n' + 1) / 2) * s + ((n' : ℝ) * (n' + 1) / 4) * Real.log (Real.exp 1 * (4 * n') * n') + ((n' : ℝ) + 1) * (1 / 2 + Real.log (Nat.factorial g) / 2 + (g / 2) * Real.log (4 * n') + g * C' + (g / 2) * Real.log (2 + h))) → s ≤ Real.log (2 + h) + C := by
  first | exact @GlobalTheory.lieSlope_numerical_end | exact GlobalTheory.lieSlope_numerical_end | (intros; apply GlobalTheory.lieSlope_numerical_end <;> assumption)
end _root_.GlobalTheory.T

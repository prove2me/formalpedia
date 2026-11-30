-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_toNat_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:21:42.182724+00:00
-- url     : https://prove2.me/submissions/ec846e47-8801-49ac-8be9-543f3b813a25

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (q : ℚ) (h : ∃ z : ℤ, q = z) (h0 : 0 ≤ q) : ((⌊q⌋.toNat : ℕ) : ℝ) = (q : ℝ) := by
  obtain ⟨z, rfl⟩ := h
  have hz : (0 : ℤ) ≤ z := by exact_mod_cast h0
  rw [Int.floor_intCast]
  have h2 : ((z.toNat : ℤ) : ℝ) = (z : ℝ) := by rw [Int.toNat_of_nonneg hz]
  rw [Rat.cast_intCast, ← h2, Int.cast_natCast]
end Formalism.MainNotions.flipTwoThree

-- Prove2me | solution 1 for GlobalTheory.Mom.abs_add_le_bStar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:16:48.743107+00:00
-- url     : https://prove2.me/submissions/df4c11cf-155c-45e6-a9b1-3be78d03342a

import Mathlib
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
import Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PrCloudAddPrNode

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Mom
variable {k r : ℕ}
attribute [instance] Flag.nG Flag.iP
namespace GlobalTheory.Mom
theorem _root_.solution {n : ℕ} (μ : Fin n → ℝ) (a : Fin n) : |μ a| + n ≤ bStar μ := by
  have := norm_le_pi_norm μ a
  rw [Real.norm_eq_abs] at this
  unfold bStar; linarith
end GlobalTheory.Mom

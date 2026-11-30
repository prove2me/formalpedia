-- Prove2me | solution 1 for GlobalTheory.rdM_smoothOnH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:09:33.208138+00:00
-- url     : https://prove2.me/submissions/ba5e76bc-9eb0-47fd-8f82-2cb63b9aaeeb

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_29.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightDerivativeSmoothOnIndefiniteUnitaryGroup
import Theorems.hex_62.hex_14.Thm_GlobalTheory_RightDerivSmooth_right_derivative_smooth_on_unitary_group

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped ContDiff
open scoped Nat Topology
noncomputable section
namespace GlobalTheory
theorem _root_.solution : ∀ (n : ℕ) (H X : Matrix (Fin n) (Fin n) ℂ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : Matrix (Fin n) (Fin n) ℂ → E), Xᴴ * H + H * X = 0 → SmoothOnH H f →
    ContinuousOn f {g | inUH H g} ∧ SmoothOnH H (rdM X f) ∧
      ∀ g, inUH H g → HasDerivAt (fun t : ℝ => f (g * NormedSpace.exp ((t : ℂ) • X))) (rdM X f g) 0 :=
  fun n H X E _ _ f hX hf => GlobalTheory.RightDerivSmooth.right_derivative_smooth_on_unitary_group n H X E f hX hf
end GlobalTheory

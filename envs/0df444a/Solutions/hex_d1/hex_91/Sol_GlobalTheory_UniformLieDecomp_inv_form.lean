-- Prove2me | solution 1 for GlobalTheory.UniformLieDecomp.inv_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:30:28.597768+00:00
-- url     : https://prove2.me/submissions/735c2426-a455-4133-a2ea-c54e3550c851

import Mathlib
import Definitions.hex_55.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraVectorDecomposition
import Definitions.hex_ab.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformBoundedRightInverse
import Definitions.hex_12.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactIsometryLieAlgebraBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.UniformLieDecomp
variable {n : ℕ}
namespace GlobalTheory.UniformLieDecomp
theorem _root_.solution (A B R : Matrix (Fin n) (Fin n) ℂ) (hR : IsUnit R.det) (hB : Rᴴ * A * R = B) :
    R⁻¹ᴴ * B * R⁻¹ = A := by
  have h1 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR
  have h2 : R⁻¹ᴴ * Rᴴ = 1 := by rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
  calc _ = (R⁻¹ᴴ * Rᴴ) * A * (R * R⁻¹) := by rw [← hB]; simp only [Matrix.mul_assoc]
    _ = A := by rw [h1, h2]; simp
end GlobalTheory.UniformLieDecomp

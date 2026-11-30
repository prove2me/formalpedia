-- Prove2me | solution 1 for GlobalTheory.UniformLieDecomp.iso_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:29:15.145375+00:00
-- url     : https://prove2.me/submissions/983f4074-4eef-4d6f-a2fb-a6e783ac0c2a

import Mathlib
import Definitions.hex_55.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraVectorDecomposition
import Definitions.hex_ab.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformBoundedRightInverse
import Definitions.hex_12.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactIsometryLieAlgebraBound
import Theorems.hex_d1.hex_91.Thm_GlobalTheory_UniformLieDecomp_inv_form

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
theorem _root_.solution (A B R : Matrix (Fin n) (Fin n) ℂ) (hR : IsUnit R.det) (hB : Rᴴ * A * R = B)
    (v : Fin n → ℂ) (hv : star v ⬝ᵥ A *ᵥ v = 0) : star (R⁻¹ *ᵥ v) ⬝ᵥ B *ᵥ (R⁻¹ *ᵥ v) = 0 := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    inv_form A B R hR hB, hv]
end GlobalTheory.UniformLieDecomp

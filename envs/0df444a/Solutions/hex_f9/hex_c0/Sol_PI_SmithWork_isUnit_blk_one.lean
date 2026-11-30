-- Prove2me | solution 1 for PI.SmithWork.isUnit_blk_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:28:35.360535+00:00
-- url     : https://prove2.me/submissions/f23eddb7-2032-4329-baed-b0c6bf0c8202

import Mathlib
import Definitions.hex_54.hex_82.Def_Formalism_PeriodIntegrals_SmithMat
import Definitions.hex_0a.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SmithNormalForm_IsUnitOneAddVecMulVec
import Theorems.hex_b6.hex_3b.Thm_PI_SmithWork_isUnit_of_mul_eq_one
import Theorems.hex_63.hex_81.Thm_PI_SmithWork_blk_mul
import Theorems.hex_b6.hex_9b.Thm_PI_SmithWork_blk_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.SmithWork
open Matrix
variable {R : Type*} [CommRing R]
variable {n : ℕ}
namespace PI.SmithWork
theorem _root_.solution {U : Matrix (Fin n) (Fin n) R} (hU : IsUnit U) : IsUnit (blk 1 U) := by
  obtain ⟨u, rfl⟩ := hU
  apply isUnit_of_mul_eq_one (B := blk 1 (↑u⁻¹ : Matrix (Fin n) (Fin n) R))
  rw [blk_mul, one_mul, Units.mul_inv, blk_one]
end PI.SmithWork

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake.inv_mul_cancel_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:06:09.82314+00:00
-- url     : https://prove2.me/submissions/f82f54ba-aa52-4f91-b104-3196626aaff5

import Mathlib
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_cd.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RandomSetSumExpectation
import Theorems.hex_bc.hex_51.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Short_Crofton_LayerCake_two_pow_ne_zero__883d21b7d331
import Theorems.hex_eb.hex_7e.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Short_Crofton_LayerCake_two_pow_ne_top__aefafa26487f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short GlobalTheory.CompanionTheory.Ar.Short.Crofton GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake
namespace GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake
theorem _root_.solution (k : ℕ) (x : ℝ≥0∞) : (2 ^ k : ℝ≥0∞)⁻¹ * (2 ^ k * x) = x := by
  rw [← mul_assoc, ENNReal.inv_mul_cancel (two_pow_ne_zero' k) (two_pow_ne_top' k), one_mul]
end GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DoubleCosetVolume.toNat_natCast_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:26:50.139886+00:00
-- url     : https://prove2.me/submissions/658ac798-bd91-4739-bc15-33e66d61a420

import Mathlib
import Definitions.hex_4e.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsTemperedCoeff
import Definitions.hex_85.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrincipalCongruence
import Definitions.hex_02.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenIsCompactPrincipal
import Definitions.hex_00.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValZpowIff
import Definitions.hex_b4.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasureImageDoubleCoset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.LocGL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DoubleCosetVolume
namespace GlobalTheory.CompanionTheory.DoubleCosetVolume
theorem _root_.solution (j : ℕ) (x : ℤ) : ((j : ℤ) * x).toNat = j * x.toNat := by
  rcases le_total 0 x with h | h
  · lift x to ℕ using h
    rw [← Nat.cast_mul, Int.toNat_natCast, Int.toNat_natCast]
  · have h1 : (j : ℤ) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    rw [Int.toNat_of_nonpos h1, Int.toNat_of_nonpos h, mul_zero]
end GlobalTheory.CompanionTheory.DoubleCosetVolume

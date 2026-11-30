-- Prove2me | solution 1 for GlobalTheory.TorsionIntegral.dbl_recip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:38:07.972876+00:00
-- url     : https://prove2.me/submissions/fc297081-3313-465c-a02e-6af9206f1104

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_88.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPTorsionIntegralAndDistinctMod
import Theorems.hex_72.hex_07.Thm_GlobalTheory_TorsionIntegral_dbl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.TorsionIntegral
namespace GlobalTheory.TorsionIntegral
theorem _root_.solution (L : PeriodPair) {w s : ℂ} (hw : w ∉ L.lattice) (hs : L.weierstrassP w * s = 1)
    (h2 : w + w ∉ L.lattice) :
    L.weierstrassP (w + w) * (2 * (s + s) - L.g₂ / 2 * s * s * (s + s) - L.g₃ * s ^ 2 * s ^ 2) =
      (1 + L.g₂ / 4 * s * s) ^ 2 + L.g₃ * s * s * (s + s) := by
  have h := dbl L hw h2
  have hx : L.weierstrassP w ≠ 0 := left_ne_zero_of_mul_eq_one hs
  obtain rfl : s = (L.weierstrassP w)⁻¹ := eq_inv_of_mul_eq_one_right hs
  generalize L.weierstrassP (w + w) = y at *
  field_simp
  linear_combination 32 * h
end GlobalTheory.TorsionIntegral

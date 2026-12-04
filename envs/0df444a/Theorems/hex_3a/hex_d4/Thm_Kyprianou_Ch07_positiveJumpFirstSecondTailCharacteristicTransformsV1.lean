-- Prove2me | Theorems.hex_3a.hex_d4.Thm_Kyprianou_Ch07_positiveJumpFirstSecondTailCharacteristicTransformsV1
-- name    : Kyprianou.Ch07.positiveJumpFirstSecondTailCharacteristicTransformsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T16:53:54.231642+00:00
-- url     : https://prove2.me/theorems/3ad427af-81c8-547e-a29b-ce6d7928c996
-- title:
--   Characteristic transforms of first and second positive jump tails
-- statement:
--   For a positive jump measure with finite first moment, its positive tail density has finite mass and its characteristic transform times i theta equals the once-compensated jump transform. For a positive jump measure with finite second moment, the integrated positive tail density has finite mass and its characteristic transform times (i theta)^2 equals the twice-compensated jump transform.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.positiveJumpFirstSecondTailCharacteristicTransformsV1 (M : Measure ℝ) [SFinite M]
    (hPos : M (Iic 0) = 0) (second : Bool)
    (hMom : (∫⁻ z, ENNReal.ofReal (if second then (max z 0)^2 else max z 0) ∂M) < ⊤) :
    let G (x : ℝ) := if 0 < x then
      if second then ∫⁻ z, ENNReal.ofReal (z-x) ∂M else M (Ioi x) else 0
    let Q := volume.withDensity G
    Q univ < ⊤ ∧
    ∀ θ : ℝ, let c := (θ:ℂ)*Complex.I
      (if second then c^2 else c) * charFun Q θ =
        ∫ z, if second then Complex.exp (c*(z:ℂ))-1-c*(z:ℂ)
          else Complex.exp (c*(z:ℂ))-1 ∂M := by sorry

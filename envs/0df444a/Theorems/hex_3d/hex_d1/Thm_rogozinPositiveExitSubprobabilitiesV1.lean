-- Prove2me | Theorems.hex_3d.hex_d1.Thm_rogozinPositiveExitSubprobabilitiesV1
-- name    : rogozinPositiveExitSubprobabilitiesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:32:23.495556+00:00
-- url     : https://prove2.me/theorems/3dd129fe-2703-50c9-bd81-3ce9de8f5f61
-- title:
--   rogozinPositiveExitSubprobabilitiesV1
-- statement:
--   Automatically extracted helper theorem rogozinPositiveExitSubprobabilitiesV1 from oversized parent candidate 58080bc6e4be5a7dc5e00d56324c2b322846228f7af9c0ce6cf7237cd6dd1c50.
-- source:
--   candidate-decomposition:c115ae59-4461-5520-9378-7a01c0c84978:58080bc6e4be5a7dc5e00d56324c2b322846228f7af9c0ce6cf7237cd6dd1c50

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_ef.hex_16.Def_Kyprianou_Ch07_StableTwoSidedExitObservables
open MeasureTheory Filter Classical
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch07
open Set Kyprianou.Ch07

theorem rogozinPositiveExitSubprobabilitiesV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ)
    (p q : ℝ)
    (hmeas : ∀ x : ℝ,
      Measurable (fun w => x + X ((firstUpOfOne X x w).untopD 0) w - 1) ∧
      Measurable (fun w => -(x + X ((firstDownOfZero X x w).untopD 0) w)))
    (hU : ∀ x y : ℝ, x ≤ 1 → 0 ≤ y →
       P {w | let tau := firstUpOfOne X x w
         tau ≠ ⊤ ∧ x + X (tau.untopD 0) w ≤ 1 + y} =
         if x = 1 then 1 else ENNReal.ofReal (rogozinPhi p (y/(1-x))))
    (hD : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
       P {w | let tau := firstDownOfZero X x w
         tau ≠ ⊤ ∧ -(x + X (tau.untopD 0) w) ≤ y} =
         if x = 0 then 1 else ENNReal.ofReal (rogozinPhi q (y/x))) :
    ∀ x : ℝ, 0 < x → x < 1 →
      upperExitOvershootLaw P X x univ ≤ 1 ∧ lowerExitOvershootLaw P X x univ ≤ 1 ∧
      upperExitOvershootLaw P X x (Iic 0) = 0 ∧ lowerExitOvershootLaw P X x (Iic 0) = 0 := by sorry

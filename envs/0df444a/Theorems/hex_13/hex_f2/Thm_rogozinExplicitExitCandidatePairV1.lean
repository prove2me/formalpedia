-- Prove2me | Theorems.hex_13.hex_f2.Thm_rogozinExplicitExitCandidatePairV1
-- name    : rogozinExplicitExitCandidatePairV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:16:40.24652+00:00
-- url     : https://prove2.me/theorems/13f2d55e-cfea-5978-aec2-ea79ab9de05b
-- title:
--   rogozinExplicitExitCandidatePairV1
-- statement:
--   Automatically extracted helper theorem rogozinExplicitExitCandidatePairV1 from oversized parent candidate ce6aecea928cd52d9b17aeeac373136b94737420c71297e5f14f5c64762c9391.
-- source:
--   candidate-decomposition:9fd27113-25be-59d4-85cb-9cd5ed066442:ce6aecea928cd52d9b17aeeac373136b94737420c71297e5f14f5c64762c9391

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_ef.hex_16.Def_Kyprianou_Ch07_StableTwoSidedExitObservables
open MeasureTheory Filter Classical
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch07

theorem rogozinExplicitExitCandidatePairV1
    (p q : Real) (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hq1 : q < 1) :
    let validExitPair : (Real → Measure Real) →
      (Real → Measure Real) → Prop := fun R L =>
      ∀ x : Real, 0 < x → x < 1 →
        R x Set.univ ≤ 1 ∧ L x Set.univ ≤ 1 ∧
        R x (Set.Iic 0) = 0 ∧ L x (Set.Iic 0) = 0
    let eqSystem : (Real → Measure Real) →
      (Real → Measure Real) → Prop := fun R L =>
      ∀ x y : Real, 0 < x → x < 1 → 0 ≤ y →
        ((R x (Set.Iic y)).toReal =
          rogozinPhi (p) (y / (1 - x)) -
            ∫ z : Real in Set.Ioi 0,
              rogozinPhi (p) (y / (1 + z)) ∂(L x)) ∧
        ((L x (Set.Iic y)).toReal =
          rogozinPhi (q) (y / x) -
            ∫ z : Real in Set.Ioi 0,
              rogozinPhi (q) (y / (1 + z)) ∂(R x))
    ∃ r l : Real → Measure Real, validExitPair r l ∧ eqSystem r l ∧
    ∀ x y : Real, 0 < x → x < 1 → 0 ≤ y →
         (r x (Set.Iic y)).toReal =
           (Real.sin (Real.pi * p) / Real.pi) *
           (1 - x) ^ (p) * x ^ (q) *
           (∫ t : Real in Set.Ioc 0 y,
             t ^ (-p) *
               (t + 1) ^ (-q) /
               (t + 1 - x) ∂volume) ∧
         (l x (Set.Iic y)).toReal =
           (Real.sin (Real.pi * q) / Real.pi) *
           x ^ (q) * (1 - x) ^ (p) *
           (∫ t : Real in Set.Ioc 0 y,
             t ^ (-q) *
               (t + 1) ^ (-p) /
               (t + x) ∂volume) := by sorry

-- Prove2me | Theorems.hex_09.hex_f5.Thm_Noba2021_Bridges_targetedTripletToChapterSixWithChapterEight
-- name    : Noba2021.Bridges.targetedTripletToChapterSixWithChapterEight
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:11:32.323452+00:00
-- url     : https://prove2.me/theorems/09f50457-c5c0-5592-86c4-e935acdce07c
-- title:
--   Chapter 8 compatible TargetedTripletToChapterSix
-- statement:
--   Use exactly the standard Chapter 8 exponent definition for the same Lévy process construction.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Theorems.hex_32.hex_53.Thm_ProbabilityTheory_integrable_levyCompensatedIntegrand
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.targetedTripletToChapterSixWithChapterEight {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hM : ∀ t, Measurable (X t)) (S : LevyKhintchineTriple)
    (hChar : ∀ t ξ, charFun (P.map (X t)) ξ =
      Complex.exp (((t:ℝ):ℂ)*Kyprianou.Ch01.levyTripleExponent S ξ)) :
    Kyprianou.Ch06.IsLevyKhintchineTriplet P X S.drift S.gaussianVariance S.levyMeasure := by sorry

-- Prove2me | Theorems.hex_02.hex_92.Thm_Noba2021_Bridges_finitePositiveJumpCoreCoordinateLawWithChapterEight
-- name    : Noba2021.Bridges.finitePositiveJumpCoreCoordinateLawWithChapterEight
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T21:14:12.757187+00:00
-- url     : https://prove2.me/theorems/029270e2-d444-55aa-a4c9-39d67f18bb19
-- title:
--   Chapter 8 compatible FinitePositiveJumpCoreCoordinateLaw
-- statement:
--   Use exactly the standard Chapter 8 exponent definition for the same Lévy process construction.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.finitePositiveJumpCoreCoordinateLawWithChapterEight {Ω Ξ : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    (M : Model P F) (R : Measure Ξ) [IsProbabilityMeasure R]
    (hfin : M.ν (Ioi 0) < ⊤)
    (J : ℝ≥0 → Ξ → ℝ) (hJ : IsLevyProcess J R) (hJm : ∀ t, Measurable (J t))
    (hJc : ∀ t ξ, charFun (R.map (J t)) ξ = Complex.exp
      (((t:ℝ):ℂ)*(∫ z in Ioi (0:ℝ), Complex.exp (Complex.I*((ξ*z:ℝ):ℂ))-1 ∂M.ν))) :
    ∃ (Λ : Type) (mΛ : MeasurableSpace Λ),
      letI : MeasurableSpace Λ := mΛ
      ∃ (Q : Measure Λ) (Y : ℝ≥0 → Λ → ℝ) (S : LevyKhintchineTriple), IsProbabilityMeasure Q ∧
        IsLevyProcess Y Q ∧ (∀ t, Measurable (Y t)) ∧
        S.levyMeasure=M.ν.restrict (Iio (0:ℝ)) ∧ S.gaussianVariance=M.σ2 ∧
        S.drift=M.γ-(∫ z in Ioi (0:ℝ), (if |z|<1 then z else 0) ∂M.ν) ∧
        (∀ t ξ, charFun (Q.map (Y t)) ξ =
          Complex.exp (((t:ℝ):ℂ)*Kyprianou.Ch01.levyTripleExponent S ξ)) ∧
        P.map (fun ω t => M.X t ω)=
          (Q.prod R).map (fun p : Λ × Ξ => fun t => Y t p.1+J t p.2) := by sorry

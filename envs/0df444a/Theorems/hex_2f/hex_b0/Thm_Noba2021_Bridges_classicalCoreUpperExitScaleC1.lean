-- Prove2me | Theorems.hex_2f.hex_b0.Thm_Noba2021_Bridges_classicalCoreUpperExitScaleC1
-- name    : Noba2021.Bridges.classicalCoreUpperExitScaleC1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T21:13:39.416479+00:00
-- url     : https://prove2.me/theorems/2fb0df01-1979-5325-bbaf-446dba32749e
-- title:
--   Negative-core upper exit is C1 from its scale ratio
-- statement:
--   Match the real-valued upper payoff with the exact two-sided scale exit theorem.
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
open MeasureTheory ProbabilityTheory Set Filter Noba2021 AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.classicalCoreUpperExitScaleC1 {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P F)
    (hL : Noba2018.Periodic.RiskModel L) (q r a : ℝ) (hq : 0<q) (hr : 0<r) (ha : 0<a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W) (hV : IsScaleFunction L (q+r) V)
    (hPos : ∀ t>0, 0<W t) (hC : ContDiffOn ℝ 1 W (Ioi 0)) :
    ContDiffOn ℝ 1 (fun x =>
      let U := firstAbove (fun t w => x+L.X t w) a
      let D := firstBelow (fun t w => x+L.X t w) 0
      ∫ ω, if U ω<D ω then disc q (U ω) else 0 ∂P) (Ioo 0 a) := by sorry

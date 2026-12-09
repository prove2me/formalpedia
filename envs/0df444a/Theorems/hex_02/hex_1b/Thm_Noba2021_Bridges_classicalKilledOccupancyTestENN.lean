-- Prove2me | Theorems.hex_02.hex_1b.Thm_Noba2021_Bridges_classicalKilledOccupancyTestENN
-- name    : Noba2021.Bridges.classicalKilledOccupancyTestENN
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T21:13:39.413705+00:00
-- url     : https://prove2.me/theorems/021bd5a1-30ca-5840-89f5-4283e12b4a9e
-- title:
--   The killed resolvent density integrates every nonnegative time-occupation test
-- statement:
--   Apply the weighted pushforward lemma to strictly pre-exit time; change the time variable and use Tonelli.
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
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.classicalKilledOccupancyTestENN {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : Measurable (fun p : ℝ≥0×Ω => X p.1 p.2))
    (a q : ℝ) (W : ℝ → ℝ) (hW : Continuous W) (x : ℝ)
    (U : Measure ℝ) (hU : IsIntervalKilledResolvent P X q a U)
    (hK : U=(volume.restrict (Icc 0 a)).withDensity
      (fun y => ENNReal.ofReal (killedIntervalDensity W a x y)))
    (hT : Measurable (fun ω => (min (tauMinus X 0 ω) (tauPlus X a ω):ℝ≥0∞)))
    (H : ℝ → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ ω, ∫⁻ t in Ici (0:ℝ),
      if (Real.toNNReal t:WithTop ℝ≥0) < min (tauMinus X 0 ω) (tauPlus X a ω)
      then ENNReal.ofReal (Real.exp (-q*t))*H (X (Real.toNNReal t) ω) else 0
      ∂(volume : Measure ℝ) ∂P) =
    ∫⁻ y in Ioo (0:ℝ) a, ENNReal.ofReal (killedIntervalDensity W a x y)*H y ∂volume := by sorry

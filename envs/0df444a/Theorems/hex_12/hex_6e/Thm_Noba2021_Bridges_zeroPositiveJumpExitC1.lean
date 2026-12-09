-- Prove2me | Theorems.hex_12.hex_6e.Thm_Noba2021_Bridges_zeroPositiveJumpExitC1
-- name    : Noba2021.Bridges.zeroPositiveJumpExitC1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T21:02:14.828256+00:00
-- url     : https://prove2.me/theorems/126e0e46-0208-5dc2-a317-b542f3193e4c
-- title:
--   Two-sided exits with zero positive jump intensity
-- statement:
--   The original process is itself spectrally negative, so the completed core head gives both exit regularities.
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
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.zeroPositiveJumpExitC1 {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a : ℝ) (hq : 0 < q) (ha : 0 < a) (hV : ¬ BV M)
    (hzero : M.ν (Ioi 0)=0) :
    ContDiffOn ℝ 1 (phiUp M q a) (Ioo 0 a) ∧ ContDiffOn ℝ 1 (phiDown M q a) (Ioo 0 a) := by sorry

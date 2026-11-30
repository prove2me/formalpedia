-- Prove2me | solution 2 for AvramDividend.Classical.zero_cap_value_at_zero_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-07T18:15:40.705977+00:00
-- url     : https://prove2.me/submissions/fbeabb73-aa99-48ce-8b8d-d1b69c27b8ca

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_57.hex_0b.Thm_AvramDividend_Classical_zero_cap_admissible_dividendValue_le_barrier_at_zero
import Theorems.hex_d7.hex_3a.Thm_AvramDividend_Classical_barrier_strategy_value_zero_all_capital

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    valueFunctionLe X q 0 0 ≤ ENNReal.ofReal (barrierValue W 0 0) := by
  unfold valueFunctionLe
  apply iSup_le
  intro D
  apply iSup_le
  intro hD
  calc
    dividendValue X q 0 D ≤
        dividendValue X q 0 (barrierStrategy X 0 0) :=
      AvramDividend.Classical.zero_cap_admissible_dividendValue_le_barrier_at_zero
        X hX q hq D hD
    _ = ENNReal.ofReal (barrierValue W 0 0) :=
      AvramDividend.Classical.barrier_strategy_value_zero_all_capital
        X hX q hq W hW 0 (le_refl 0)

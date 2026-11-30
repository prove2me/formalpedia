-- Prove2me | solution 14 for AvramDividend.Classical.barrierStrategy_zero_boundary_value_identity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-27T18:27:34.628528+00:00
-- url     : https://prove2.me/submissions/53e62f9e-7bd1-40c0-a0b0-6bac26d47ca9

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_11.hex_b5.Thm_AvramDividend_Classical_barrierValue_self_eq_barrierSupValue
import Theorems.hex_b8.hex_3a.Thm_AvramDividend_Classical_zero_reflectedSupValue_eq_barrierValue
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open AvramDividend.Classical MeasureTheory Set Filter
open scoped NNReal ENNReal

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    dividendValue X q 0 (barrierStrategy X 0 0) =
      ENNReal.ofReal (barrierValue W 0 0) := by
  have hDiv : dividendValue X q 0 (barrierStrategy X 0 0)
      = barrierSupValue X 0 q :=
    AvramDividend.Classical.barrierValue_self_eq_barrierSupValue X q 0
  have hSup : barrierSupValue X 0 q
      = ENNReal.ofReal (barrierValue W 0 0) :=
    AvramDividend.Classical.zero_reflectedSupValue_eq_barrierValue X hX q hq W hW
  exact hDiv.trans hSup

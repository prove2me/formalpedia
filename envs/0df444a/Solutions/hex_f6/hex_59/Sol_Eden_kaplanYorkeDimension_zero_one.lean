-- Prove2me | solution 1 for Eden.kaplanYorkeDimension_zero_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:55:19.469946+00:00
-- url     : https://prove2.me/submissions/b14f2d20-4089-4c98-a3f0-97c4dc025222

import Definitions.hex_3a.hex_bc.Def_Eden_SpectrumTable
import Definitions.hex_ec.hex_e9.Def_Eden_FiniteTimeDimension
import Definitions.hex_60.hex_65.Def_Eden_DimensionTable
import Theorems.hex_ef.hex_8a.Thm_Eden_kaplanYorkeDimension_of_index_between
import Theorems.hex_08.hex_6a.Thm_Eden_kaplanYorkeIndex_eq


set_option autoImplicit true
noncomputable section
open Eden
namespace Eden
theorem _root_.solution {c : ℝ} (hc : 4 < c) :
    kaplanYorkeDimension ![2, 0, -2, -2, -c] = 3 := by
  have hi : kaplanYorkeIndex ![2, 0, -2, -2, -c] = 3 := by
    apply kaplanYorkeIndex_eq (by omega)
      (by norm_num [spectrumPartialSum, spectrumEntry, Finset.sum_range_succ])
    intro k hk hk₅
    interval_cases k <;>
      norm_num [spectrumPartialSum, spectrumEntry, Finset.sum_range_succ] at *
    all_goals linarith
  rw [kaplanYorkeDimension_of_index_between hi (by omega) (by omega)]
  norm_num [spectrumPartialSum, spectrumEntry, Finset.sum_range_succ]
end Eden

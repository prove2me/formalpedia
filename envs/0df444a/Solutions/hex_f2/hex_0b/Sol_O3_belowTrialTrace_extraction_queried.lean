-- Prove2me | solution 1 for O3.belowTrialTrace_extraction_queried
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:56:37.669533+00:00
-- url     : https://prove2.me/submissions/d666a2dd-6daf-467c-bb48-aa1024676a85

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_06.hex_23.Def_O3_BelowTwo
import Theorems.hex_06.hex_1c.Thm_O3_belowWeight_zero
import Theorems.hex_83.hex_05.Thm_O3_belowWeight_one
import Theorems.hex_69.hex_64.Thm_O3_belowPhaseTrace_length
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right


attribute [local simp] O3.belowWeight_zero
attribute [local simp] O3.belowWeight_one
attribute [local simp] O3.belowPhaseTrace_length

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {d N : ℕ} (oracle : PairOracle d)
    (y accelerated : Fin N → Vec d) (extraction : Vec d) :
    extraction ∈
      (belowTrialTrace oracle y accelerated extraction).map Observation.point := by
  apply List.mem_map.mpr
  refine ⟨oracle.observe extraction, ?_, rfl⟩
  simp [belowTrialTrace]
end O3

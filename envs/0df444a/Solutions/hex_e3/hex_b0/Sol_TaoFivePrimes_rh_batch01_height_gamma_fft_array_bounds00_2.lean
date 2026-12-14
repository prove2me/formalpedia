-- Prove2me | solution 2 for TaoFivePrimes.rh_batch01_height_gamma_fft_array_bounds00
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:43.628705+00:00
-- url     : https://prove2.me/submissions/082a44bb-a812-4903-9595-d37baf419666

import Mathlib
import Definitions.hex_47.hex_d0.Def_TaoFivePrimes_RHBatch01FFTInputR00
import Definitions.hex_01.hex_97.Def_TaoFivePrimes_RHBatch01FFTInputI00
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHBatch01FFTInputR00.rows,RHBatch01FFTInputI00.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide

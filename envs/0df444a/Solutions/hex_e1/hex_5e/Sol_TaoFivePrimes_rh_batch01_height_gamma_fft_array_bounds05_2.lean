-- Prove2me | solution 2 for TaoFivePrimes.rh_batch01_height_gamma_fft_array_bounds05
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:43.316735+00:00
-- url     : https://prove2.me/submissions/77c6bccf-80e7-4568-ac3f-1208262e89bb

import Mathlib
import Definitions.hex_70.hex_be.Def_TaoFivePrimes_RHBatch01FFTInputR05
import Definitions.hex_e4.hex_b7.Def_TaoFivePrimes_RHBatch01FFTInputI05
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHBatch01FFTInputR05.rows,RHBatch01FFTInputI05.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide

-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_fft_array_bounds25
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:42.656278+00:00
-- url     : https://prove2.me/submissions/3bbe160a-661e-44aa-90d5-9648b9dd79b7

import Mathlib
import Definitions.hex_d0.hex_ed.Def_TaoFivePrimes_RHHighFFTInputR25
import Definitions.hex_4f.hex_5d.Def_TaoFivePrimes_RHHighFFTInputI25
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHHighFFTInputR25.rows,RHHighFFTInputI25.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide

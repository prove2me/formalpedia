-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_fft_array_bounds18
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:42.713451+00:00
-- url     : https://prove2.me/submissions/9a2f566c-b7da-406e-968e-b6258c40d60e

import Mathlib
import Definitions.hex_25.hex_66.Def_TaoFivePrimes_RHHighFFTInputR18
import Definitions.hex_27.hex_ba.Def_TaoFivePrimes_RHHighFFTInputI18
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHHighFFTInputR18.rows,RHHighFFTInputI18.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide

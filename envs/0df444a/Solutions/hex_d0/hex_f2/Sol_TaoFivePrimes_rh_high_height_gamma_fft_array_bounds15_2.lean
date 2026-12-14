-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_fft_array_bounds15
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:42.831686+00:00
-- url     : https://prove2.me/submissions/2294f061-5872-4a0b-bcfb-9b4ef10b08ac

import Mathlib
import Definitions.hex_c9.hex_87.Def_TaoFivePrimes_RHHighFFTInputR15
import Definitions.hex_c5.hex_94.Def_TaoFivePrimes_RHHighFFTInputI15
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHHighFFTInputR15.rows,RHHighFFTInputI15.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide

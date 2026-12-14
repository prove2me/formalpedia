-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_fft_array_bounds24
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:42.71572+00:00
-- url     : https://prove2.me/submissions/d1af6502-0ec4-4e4f-a256-5a3d2c513c13

import Mathlib
import Definitions.hex_43.hex_ee.Def_TaoFivePrimes_RHHighFFTInputR24
import Definitions.hex_bf.hex_89.Def_TaoFivePrimes_RHHighFFTInputI24
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHHighFFTInputR24.rows,RHHighFFTInputI24.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide

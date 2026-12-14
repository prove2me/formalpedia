-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_fft_array_bounds03
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:43.204787+00:00
-- url     : https://prove2.me/submissions/abeba4b5-e6ea-46d3-87af-c7fe038468ca

import Mathlib
import Definitions.hex_92.hex_db.Def_TaoFivePrimes_RHHighFFTInputR03
import Definitions.hex_4f.hex_02.Def_TaoFivePrimes_RHHighFFTInputI03
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHHighFFTInputR03.rows,RHHighFFTInputI03.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide

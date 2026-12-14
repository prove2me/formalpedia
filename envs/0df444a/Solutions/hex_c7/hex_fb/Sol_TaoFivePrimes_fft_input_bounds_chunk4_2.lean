-- Prove2me | solution 2 for TaoFivePrimes.fft_input_bounds_chunk4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:43.791726+00:00
-- url     : https://prove2.me/submissions/75e66430-f9b4-4a98-bce1-be52035c2344

import Definitions.hex_18.hex_d3.Def_TaoFivePrimes_RHHighFFTInputR14
import Definitions.hex_b7.hex_66.Def_TaoFivePrimes_RHHighFFTInputI14
import Definitions.hex_c9.hex_87.Def_TaoFivePrimes_RHHighFFTInputR15
import Definitions.hex_c5.hex_94.Def_TaoFivePrimes_RHHighFFTInputI15
import Definitions.hex_9a.hex_17.Def_TaoFivePrimes_RHHighFFTInputR16
import Definitions.hex_05.hex_88.Def_TaoFivePrimes_RHHighFFTInputI16
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows ∈ [RHHighFFTInputR14.rows,RHHighFFTInputI14.rows,RHHighFFTInputR15.rows,RHHighFFTInputI15.rows,RHHighFFTInputR16.rows,RHHighFFTInputI16.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide

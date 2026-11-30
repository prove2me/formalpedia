-- Prove2me | solution 1 for TaoFivePrimes.rh_high_height_gamma_fft_array_bounds15
-- status  : ACCEPTED   (prove)
-- author  : @raresbuhai
-- created : 2026-10-15T08:36:38.648845+00:00
-- url     : https://prove2.me/submissions/7cd80511-9ad2-43a4-bfc8-9211ed82cf20

import Mathlib
import Definitions.hex_c9.hex_87.Def_TaoFivePrimes_RHHighFFTInputR15
import Definitions.hex_c5.hex_94.Def_TaoFivePrimes_RHHighFFTInputI15
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
theorem solution :
  ∀ rows∈[RHHighFFTInputR15.rows,RHHighFFTInputI15.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  intro rows hr
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl|rfl <;> decide +kernel

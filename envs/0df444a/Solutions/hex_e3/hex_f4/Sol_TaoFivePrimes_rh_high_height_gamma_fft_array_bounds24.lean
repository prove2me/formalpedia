-- Prove2me | solution 1 for TaoFivePrimes.rh_high_height_gamma_fft_array_bounds24
-- status  : ACCEPTED   (prove)
-- author  : @raresbuhai
-- created : 2026-10-15T09:17:21.067183+00:00
-- url     : https://prove2.me/submissions/341b2cd6-aa62-4533-be0b-cc8c8ec2a08f

import Mathlib
import Definitions.hex_43.hex_ee.Def_TaoFivePrimes_RHHighFFTInputR24
import Definitions.hex_bf.hex_89.Def_TaoFivePrimes_RHHighFFTInputI24
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
theorem solution :
  ∀ rows∈[RHHighFFTInputR24.rows,RHHighFFTInputI24.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  intro rows hr
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl|rfl <;> decide +kernel

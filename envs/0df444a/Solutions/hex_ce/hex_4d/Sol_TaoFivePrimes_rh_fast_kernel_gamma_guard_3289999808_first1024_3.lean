-- Prove2me | solution 3 for TaoFivePrimes.rh_fast_kernel_gamma_guard_3289999808_first1024
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:42.631375+00:00
-- url     : https://prove2.me/submissions/12596a65-a51f-471e-817c-64407e423427

import Definitions.hex_52.hex_24.Def_TaoFivePrimes_RHFastKernelGammaArithmetic
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ i : Nat, 0 ≤ i → i < 1024 → RHFastKernelGammaGuards.guard (RHFastKernelGammaArithmetic.compute 3289999808 i)=true := by
  first | rfl | decide

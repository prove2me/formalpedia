-- Prove2me | solution 1 for TaoFivePrimes.rh_direct_132_gamma_panel_1_chunk_1
-- status  : ACCEPTED   (prove)
-- author  : @Johan Mercedes
-- created : 2026-10-28T00:12:26.276624+00:00
-- url     : https://prove2.me/submissions/5ed1c497-e0ca-430b-887a-7fa1576cd08c

import Definitions.hex_26.hex_05.Def_TaoFivePrimes_RHDirect132Integer
import Definitions.hex_b9.hex_08.Def_TaoFivePrimes_RHDirect132GammaData0
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem solution : ∀ m : Fin 20,
    (RHDirect132Integer.gammaRe 1 (20+m.val),
      RHDirect132Integer.gammaIm 1 (20+m.val)) =
      ((TaoFivePrimes_RHDirect132GammaData0.getD 1 []).getD (20+m.val) (0,0)) := by
  decide +kernel

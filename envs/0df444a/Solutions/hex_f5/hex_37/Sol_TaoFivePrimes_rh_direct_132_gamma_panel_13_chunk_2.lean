-- Prove2me | solution 1 for TaoFivePrimes.rh_direct_132_gamma_panel_13_chunk_2
-- status  : ACCEPTED   (prove)
-- author  : @Johan Mercedes
-- created : 2026-10-28T00:18:49.235984+00:00
-- url     : https://prove2.me/submissions/139f1d73-d8b9-4a36-bd30-e17fb388498f

import Definitions.hex_26.hex_05.Def_TaoFivePrimes_RHDirect132Integer
import Definitions.hex_59.hex_0d.Def_TaoFivePrimes_RHDirect132GammaData3
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem solution : ∀ m : Fin 20,
    (RHDirect132Integer.gammaRe 13 (40+m.val),
      RHDirect132Integer.gammaIm 13 (40+m.val)) =
      ((TaoFivePrimes_RHDirect132GammaData3.getD 1 []).getD (40+m.val) (0,0)) := by
  decide +kernel

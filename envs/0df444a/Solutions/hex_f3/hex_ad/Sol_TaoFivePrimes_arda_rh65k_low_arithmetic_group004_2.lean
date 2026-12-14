-- Prove2me | solution 2 for TaoFivePrimes.arda_rh65k_low_arithmetic_group004
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:54:31.663715+00:00
-- url     : https://prove2.me/submissions/76d36e4f-cf32-4773-ae24-26fbc042c9d6

import Definitions.hex_b1.hex_bc.Def_ArdaRH65K_LowData004
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    (RS5.bandOK' RH65K_Low_0032.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0032.samples = 127) ∧
    (RS5.bandOK' RH65K_Low_0033.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0033.samples = 127) ∧
    (RS5.bandOK' RH65K_Low_0034.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0034.samples = 127) ∧
    (RS5.bandOK' RH65K_Low_0035.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0035.samples = 127) ∧
    (RS5.bandOK' RH65K_Low_0036.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0036.samples = 127) ∧
    (RS5.bandOK' RH65K_Low_0037.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0037.samples = 127) ∧
    (RS5.bandOK' RH65K_Low_0038.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0038.samples = 127) ∧
    (RS5.bandOK' RH65K_Low_0039.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0039.samples = 127) := by
  first | rfl | decide

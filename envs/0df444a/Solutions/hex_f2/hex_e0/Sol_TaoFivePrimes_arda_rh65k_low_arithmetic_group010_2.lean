-- Prove2me | solution 2 for TaoFivePrimes.arda_rh65k_low_arithmetic_group010
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:44.005657+00:00
-- url     : https://prove2.me/submissions/0f52e0df-75f7-4947-923c-d1a9a8caf021

import Definitions.hex_e9.hex_30.Def_ArdaRH65K_LowData010
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    (RS5.bandOK' RH65K_Low_0080.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0080.samples = 127) ∧
    (RS5.bandOK' RH65K_Low_0081.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0081.samples = 127) ∧
    (RS5.bandOK' RH65K_Low_0082.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0082.samples = 127) ∧
    (RS5.bandOK' RH65K_Low_0083.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0083.samples = 127) ∧
    (RS5.bandOK' RH65K_Low_0084.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0084.samples = 103) := by
  first | rfl | decide

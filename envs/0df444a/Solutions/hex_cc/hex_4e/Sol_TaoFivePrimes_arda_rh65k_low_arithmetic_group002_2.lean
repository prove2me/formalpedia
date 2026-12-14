-- Prove2me | solution 2 for TaoFivePrimes.arda_rh65k_low_arithmetic_group002
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:54:31.515454+00:00
-- url     : https://prove2.me/submissions/431dfd1a-c527-4ff9-939b-b5fdfa4f103d

import Definitions.hex_c5.hex_0f.Def_ArdaRH65K_LowData002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    (RS5.bandOK RH65K_Low_0016.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0016.samples = 127) ∧
    (RS5.bandOK RH65K_Low_0017.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0017.samples = 127) ∧
    (RS5.bandOK RH65K_Low_0018.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0018.samples = 127) ∧
    (RS5.bandOK RH65K_Low_0019.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0019.samples = 127) ∧
    (RS5.bandOK RH65K_Low_0020.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0020.samples = 127) ∧
    (RS5.bandOK RH65K_Low_0021.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0021.samples = 127) ∧
    (RS5.bandOK RH65K_Low_0022.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0022.samples = 127) ∧
    (RS5.bandOK RH65K_Low_0023.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0023.samples = 127) := by
  first | rfl | decide

-- Prove2me | solution 2 for AirrF39SrgSedentariness.sq_ge_four
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:30:57.676833+00:00
-- url     : https://prove2.me/submissions/78d2b5af-1dcc-4b31-931b-4bafb42017fb

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem solution (k : Nat) : (k + 2) * (k + 2) ≥ 4 := by
  have h : 2 * 2 ≤ (k + 2) * (k + 2) := Nat.mul_le_mul (by omega) (by omega)
  omega

-- Prove2me | solution 1 for ThresholdTwinSNFCore.seidel_sign_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:40:10.373707+00:00
-- url     : https://prove2.me/submissions/cfd06388-9584-41b9-913e-af695bfee823

import Definitions.hex_bf.hex_9e.Def_ThresholdTwinSNFCore_8KBTMY

open ThresholdTwinSNFCore

theorem solution (tau : Nat) (h : tau ≤ 1) :
    ((1 : Int) - 2 * (tau : Int)) * ((1 : Int) - 2 * (tau : Int)) = 1 := by
  have hcases : tau = 0 ∨ tau = 1 := by omega
  rcases hcases with rfl | rfl <;> decide

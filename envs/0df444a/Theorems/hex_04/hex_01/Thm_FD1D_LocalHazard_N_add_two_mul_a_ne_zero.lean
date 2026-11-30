-- Prove2me | Theorems.hex_04.hex_01.Thm_FD1D_LocalHazard_N_add_two_mul_a_ne_zero
-- name    : FD1D.LocalHazard.N_add_two_mul_a_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T09:52:49.764231+00:00
-- url     : https://prove2.me/theorems/0401c1e5-6d5d-468b-a57c-27271089b758
-- title:
--   Local Hazard: N add two mul a ne zero
-- statement:
--   The Local Hazard construction uses the N add two mul a ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Hazard.lean#L106-L108
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Hazard.lean#L106-L108

import Definitions.hex_5c.hex_65.Def_FD1D_Basic
import Definitions.hex_d2.hex_be.Def_FD1D_Hazard
set_option autoImplicit true
open FD1D
noncomputable section
open FD1D.LocalHazard

theorem FD1D.LocalHazard.N_add_two_mul_a_ne_zero {a : ℝ} (ha : 0 < a) (x y : ℕ) :
    N x y + 2 * a ≠ 0 := by sorry

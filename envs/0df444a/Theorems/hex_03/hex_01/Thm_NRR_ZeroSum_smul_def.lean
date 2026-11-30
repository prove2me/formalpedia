-- Prove2me | Theorems.hex_03.hex_01.Thm_NRR_ZeroSum_smul_def
-- name    : NRR.ZeroSum.smul_def
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:04:18.893512+00:00
-- url     : https://prove2.me/theorems/030184f2-f27f-4d9b-bdcc-e597da9eb635
-- title:
--   Zero Sum: smul def
-- statement:
--   The Zero Sum construction uses the smul def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Representation/ZeroSum.lean#L90-L91
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Representation/ZeroSum.lean#L90-L91

import Mathlib
import Definitions.hex_c9.hex_57.Def_NRR_Representation_ZeroSum
set_option autoImplicit true
open NRR
variable {n : ℕ}

theorem NRR.ZeroSum.smul_def (σ : Equiv.Perm (Fin n)) (v : ZeroSum n) :
    σ • v = ZeroSum.relabel σ v := by sorry

attribute [defeq] NRR.ZeroSum.smul_def

-- Prove2me | Theorems.hex_3f.hex_0e.Thm_NRR_Config_action_free
-- name    : NRR.Config.action_free
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:18:39.916181+00:00
-- url     : https://prove2.me/theorems/3f0e9bf8-c0c6-415e-b7ae-5e9e41fcb4c3
-- title:
--   Config: action free
-- statement:
--   The `Sₙ`‑action on the configuration space is free.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConfigurationSpace.lean#L126-L127
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConfigurationSpace.lean#L126-L127

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
set_option autoImplicit true
open NRR
open NRR
open NRR.Config

theorem NRR.Config.action_free (n : ℕ) {σ : Equiv.Perm (Fin n)} {p : Config n} (h : σ • p = p) : σ = 1 := by sorry

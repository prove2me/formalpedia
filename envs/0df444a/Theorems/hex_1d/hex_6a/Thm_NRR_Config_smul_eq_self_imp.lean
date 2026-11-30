-- Prove2me | Theorems.hex_1d.hex_6a.Thm_NRR_Config_smul_eq_self_imp
-- name    : NRR.Config.smul_eq_self_imp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:33:32.591517+00:00
-- url     : https://prove2.me/theorems/1d6aae56-8d77-5e6a-87fa-3fd75cdfc050
-- title:
--   Config: smul eq self imp
-- statement:
--   **Freeness for the `MulAction`.** Wrapper over `Config.relabel_eq_self_imp`: if the
--   `Sₙ`‑action fixes a configuration then the permutation is the identity.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConfigurationSpace.lean#L121-L123
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConfigurationSpace.lean#L121-L123

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
set_option autoImplicit true
open NRR
open NRR
open NRR.Config

theorem NRR.Config.smul_eq_self_imp {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Config n)
    (h : σ • s = s) : σ = 1 := by sorry

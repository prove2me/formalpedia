-- Prove2me | Theorems.hex_2b.hex_ad.Thm_NRR_Config_smul_def
-- name    : NRR.Config.smul_def
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:18:14.349576+00:00
-- url     : https://prove2.me/theorems/2bada4c9-f59a-5639-a40b-bd6fb6c922c0
-- title:
--   Config: smul def
-- statement:
--   The Config construction uses the smul def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConfigurationSpace.lean#L87-L88
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConfigurationSpace.lean#L87-L88

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
set_option autoImplicit true
open NRR
open NRR
open NRR.Config

theorem NRR.Config.smul_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Config n) :
    σ • s = relabel σ s := by sorry

attribute [defeq] NRR.Config.smul_def

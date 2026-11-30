-- Prove2me | Theorems.hex_31.hex_4a.Thm_ULHC_TF_layer_sub
-- name    : ULHC.TF.layer_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T02:35:59.677124+00:00
-- url     : https://prove2.me/theorems/314a1bbf-4d26-41dc-9799-1ae25efadfad
-- title:
--   TF: layer sub
-- statement:
--   The TF construction uses the layer sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/TwoFactor.lean#L211-L216
-- source:
--   https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/TwoFactor.lean#L211-L216

import Definitions.hex_c2.hex_73.Def_ULHC_StripCount
import Definitions.hex_5f.hex_11.Def_ULHC_TwoFactor
set_option autoImplicit true
open ULHC
open Finset
open ULHC.TF

theorem ULHC.TF.layer_sub {V : Finset Pt} {F : Finset Edge} (k : ℕ) : layer V F k ⊆ V := by sorry

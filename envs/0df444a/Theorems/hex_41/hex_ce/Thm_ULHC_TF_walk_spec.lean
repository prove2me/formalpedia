-- Prove2me | Theorems.hex_41.hex_ce.Thm_ULHC_TF_walk_spec
-- name    : ULHC.TF.walk_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T03:48:05.949108+00:00
-- url     : https://prove2.me/theorems/41cecaaf-660d-48d4-a645-934c9920a073
-- title:
--   TF: walk spec
-- statement:
--   The TF construction uses the walk spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/TwoFactor.lean#L379-L502
-- source:
--   https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/TwoFactor.lean#L379-L502

import Definitions.hex_c2.hex_73.Def_ULHC_StripCount
import Definitions.hex_5f.hex_11.Def_ULHC_TwoFactor
set_option autoImplicit true
open ULHC
open Finset
open ULHC.TF

theorem ULHC.TF.walk_spec {V : Finset Pt} {F0 : Finset Edge} (hF0 : Good V F0) (k : ℕ) :
    ∀ v F, WInv V F0 k v F →
      Good V (walk V F0 (layersBelow V F0 k) v F) ∧
        (walk V F0 (layersBelow V F0 k) v F).card = F0.card + 1 := by sorry

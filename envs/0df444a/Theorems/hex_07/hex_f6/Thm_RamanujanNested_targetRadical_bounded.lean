-- Prove2me | Theorems.hex_07.hex_f6.Thm_RamanujanNested_targetRadical_bounded
-- name    : RamanujanNested.targetRadical_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:54:34.425973+00:00
-- url     : https://prove2.me/theorems/07f6ace0-9ca0-49b2-bfd4-6ce246a7ac47
-- title:
--   Ramanujan Nested: target Radical bounded
-- statement:
--   **Boundedness for the target radical**, directly from `Bounds.lean`:
--   every truncation of the constant-`targetCoeff t`-radical lies in `[0, t]`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/TargetRadical.lean#L58-L64
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/TargetRadical.lean#L58-L64

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Mathlib
public import Definitions.hex_06.hex_a5.Def_RamanujanNested_TargetRadical
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.targetRadical_bounded {t T : ℝ} (ht : 1 ≤ t) (hT0 : 0 ≤ T) (hTt : T ≤ t) (d : ℕ) :
    0 ≤ rollUp (fun _ => targetCoeff t) T d ∧ rollUp (fun _ => targetCoeff t) T d ≤ t := by sorry

-- Prove2me | Theorems.hex_24.hex_14.Thm_RamanujanNested_targetRadical_tendsto
-- name    : RamanujanNested.targetRadical_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:58:29.660596+00:00
-- url     : https://prove2.me/theorems/2414b318-b245-45ae-ba50-85563a01fda0
-- title:
--   Ramanujan Nested: target Radical tendsto
-- statement:
--   **Convergence to exactly `t`.** Combining the geometric bound with the
--   ratio being `< 1`: the constant-`targetCoeff t` radical tends to `t` — not
--   merely bounded by it, but converging to it exactly, with an explicit rate.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/TargetRadical.lean#L133-L151
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/TargetRadical.lean#L133-L151

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Mathlib
public import Definitions.hex_06.hex_a5.Def_RamanujanNested_TargetRadical
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.targetRadical_tendsto {t T : ℝ} (ht : 1 ≤ t) (hT0 : 0 ≤ T) (hTt : T ≤ t) :
    Filter.Tendsto (fun d => rollUp (fun _ => targetCoeff t) T d) Filter.atTop (nhds t) := by sorry

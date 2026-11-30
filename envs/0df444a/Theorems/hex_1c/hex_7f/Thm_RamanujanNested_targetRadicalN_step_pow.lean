-- Prove2me | Theorems.hex_1c.hex_7f.Thm_RamanujanNested_targetRadicalN_step_pow
-- name    : RamanujanNested.targetRadicalN_step_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:56:56.718803+00:00
-- url     : https://prove2.me/theorems/1c7f0af8-658f-4068-8870-fb6c59a8e92b
-- title:
--   Ramanujan Nested: target Radical N step pow
-- statement:
--   The n-th-power identity for one recursion step: `V'^n = 1+a\cdot V`,
--   converting the `rpow`-defined recursion back to an ordinary polynomial
--   equation — the one place this file bridges `rpow` and `pow`, same pattern as
--   `NthRootChain.lean`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/TargetRadicalNthRoot.lean#L99-L114
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/TargetRadicalNthRoot.lean#L99-L114

module
public import Definitions.hex_06.hex_a5.Def_RamanujanNested_TargetRadical
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_db.hex_11.Def_RamanujanNested_TargetRadicalNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.targetRadicalN_step_pow {n : ℕ} (hn : 2 ≤ n) {t T : ℝ} (ht : 1 ≤ t) (hT0 : 0 ≤ T)
    (hTt : T ≤ t) (d : ℕ) :
    (rollUpN n (fun _ => targetCoeffN n t) T (d + 1)) ^ n =
      1 + targetCoeffN n t * rollUpN n (fun _ => targetCoeffN n t) T d := by sorry

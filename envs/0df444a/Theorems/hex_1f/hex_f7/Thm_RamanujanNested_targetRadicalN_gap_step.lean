-- Prove2me | Theorems.hex_1f.hex_f7.Thm_RamanujanNested_targetRadicalN_gap_step
-- name    : RamanujanNested.targetRadicalN_gap_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:56:56.137664+00:00
-- url     : https://prove2.me/theorems/1ff7beaa-ca1d-4334-a15f-28e60ecc7cd4
-- title:
--   Ramanujan Nested: target Radical N gap step
-- statement:
--   **One contraction step, generalized.** The gap to the target `t` shrinks
--   by the factor `\rho_n = a/t^{n-1} = 1-1/t^n` at every layer.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/TargetRadicalNthRoot.lean#L118-L150
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/TargetRadicalNthRoot.lean#L118-L150

module
public import Definitions.hex_06.hex_a5.Def_RamanujanNested_TargetRadical
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_db.hex_11.Def_RamanujanNested_TargetRadicalNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.targetRadicalN_gap_step {n : ℕ} (hn : 2 ≤ n) {t T : ℝ} (ht : 1 ≤ t) (hT0 : 0 ≤ T)
    (hTt : T ≤ t) (d : ℕ) :
    t - rollUpN n (fun _ => targetCoeffN n t) T (d + 1) ≤
      (targetCoeffN n t / t ^ (n - 1)) * (t - rollUpN n (fun _ => targetCoeffN n t) T d) := by sorry

-- Prove2me | Theorems.hex_11.hex_e5.Thm_Erdos274_ApexCharging_shift_up_isUpperSet
-- name    : Erdos274.ApexCharging.shift_up_isUpperSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:26.827648+00:00
-- url     : https://prove2.me/theorems/11e58ff5-40e3-4acf-91a3-1565b6e991bc
-- title:
--   Apex Charging: shift up is Upper Set
-- statement:
--   The Apex Charging construction uses the shift up is Upper Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L215-L218
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L215-L218

module
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Order.UpperLower.Closure
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ApexCharging
open Set ExpWeight
open scoped ENNReal
variable {ι : Type*}
variable [DecidableEq ι] {i j : ι} {t : ℕ}
omit [DecidableEq ι]

theorem Erdos274.ApexCharging.shift_up_isUpperSet (H : Set (ι → ℕ)) (e : ι → ℕ) : IsUpperSet (shift e (up H)) := by sorry

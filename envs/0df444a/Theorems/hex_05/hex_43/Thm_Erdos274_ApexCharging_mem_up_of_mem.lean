-- Prove2me | Theorems.hex_05.hex_43.Thm_Erdos274_ApexCharging_mem_up_of_mem
-- name    : Erdos274.ApexCharging.mem_up_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:07:10.4631+00:00
-- url     : https://prove2.me/theorems/05435ece-ec4f-548f-8bee-2e8343507eff
-- title:
--   Apex Charging: mem up of mem
-- statement:
--   The Apex Charging construction uses the mem up of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L56-L57
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L56-L57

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

theorem Erdos274.ApexCharging.mem_up_of_mem {H : Set (ι → ℕ)} {h : ι → ℕ} (hh : h ∈ H) : h ∈ up H := by sorry

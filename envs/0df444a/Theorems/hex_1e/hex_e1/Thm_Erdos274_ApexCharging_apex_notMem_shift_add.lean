-- Prove2me | Theorems.hex_1e.hex_e1.Thm_Erdos274_ApexCharging_apex_notMem_shift_add
-- name    : Erdos274.ApexCharging.apex_notMem_shift_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:17.093362+00:00
-- url     : https://prove2.me/theorems/1ee1a005-3732-4315-9bf4-2d3eba887aed
-- title:
--   Apex Charging: apex not Mem shift add
-- statement:
--   Neither apex of a minimal head lies in `U + eᵢ + eⱼ`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L120-L139
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L120-L139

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

theorem Erdos274.ApexCharging.apex_notMem_shift_add {H₀ : Set (ι → ℕ)} (hH₀ : IsAntichain (· ≤ ·) H₀)
    (hij : i ≠ j) (ht : 1 ≤ t) {h : ι → ℕ} (hh : h ∈ H₀) :
    h + Pi.single j 1 ∉ shift (Pi.single i t + Pi.single j 1) (up H₀) ∧
      h + Pi.single i t ∉ shift (Pi.single i t + Pi.single j 1) (up H₀) := by sorry

-- Prove2me | Theorems.hex_38.hex_49.Thm_Erdos274_ApexCharging_apex_eq_mem_defect
-- name    : Erdos274.ApexCharging.apex_eq_mem_defect
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:08.578089+00:00
-- url     : https://prove2.me/theorems/3849d6a7-b74b-5f64-9ddf-6d0dd5f332a5
-- title:
--   Apex Charging: apex eq mem defect
-- statement:
--   A point that is both an exact-7 apex and an exact-8 apex lies in `𝒟`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L156-L160
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L156-L160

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

theorem Erdos274.ApexCharging.apex_eq_mem_defect {H₀ : Set (ι → ℕ)} (hH₀ : IsAntichain (· ≤ ·) H₀)
    (hij : i ≠ j) (ht : 1 ≤ t) {h h' : ι → ℕ} (hh : h ∈ H₀) (hh' : h' ∈ H₀)
    (heq : h + Pi.single j 1 = h' + Pi.single i t) :
    h + Pi.single j 1 ∈ defect (up H₀) (Pi.single i t) (Pi.single j 1) := by sorry

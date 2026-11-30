-- Prove2me | Theorems.hex_17.hex_64.Thm_Erdos274_ApexCharging_apexI_mem_defect
-- name    : Erdos274.ApexCharging.apexI_mem_defect
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:09.156542+00:00
-- url     : https://prove2.me/theorems/176440ed-34d4-400a-a2c1-678c64c2a82f
-- title:
--   Apex Charging: apex I mem defect
-- statement:
--   An exact-8 apex in `U + eⱼ` lies in `𝒟`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L149-L153
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L149-L153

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

theorem Erdos274.ApexCharging.apexI_mem_defect {H₀ : Set (ι → ℕ)} (hH₀ : IsAntichain (· ≤ ·) H₀)
    (hij : i ≠ j) (ht : 1 ≤ t) {h : ι → ℕ} (hh : h ∈ H₀)
    (hj : h + Pi.single i t ∈ shift (Pi.single j 1) (up H₀)) :
    h + Pi.single i t ∈ defect (up H₀) (Pi.single i t) (Pi.single j 1) := by sorry

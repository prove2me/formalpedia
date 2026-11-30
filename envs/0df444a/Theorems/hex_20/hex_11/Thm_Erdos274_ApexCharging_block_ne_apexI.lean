-- Prove2me | Theorems.hex_20.hex_11.Thm_Erdos274_ApexCharging_block_ne_apexI
-- name    : Erdos274.ApexCharging.block_ne_apexI
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:29.629831+00:00
-- url     : https://prove2.me/theorems/20111ed0-2592-4a7e-bd4f-c689296e0ece
-- title:
--   Apex Charging: block ne apex I
-- statement:
--   **A block misses the exact-8 apexes.**  If `h + eⱼ ∈ 𝒟`, `0 < m`, and
--   `h + eⱼ + m·δᵢ = h' + eᵢ` for a minimal `h'`, we have a contradiction: the
--   witness of `h + eⱼ ∈ U + eᵢ` would sit strictly below `h'`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L277-L300
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L277-L300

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

theorem Erdos274.ApexCharging.block_ne_apexI {H₀ : Set (ι → ℕ)} (hH₀ : IsAntichain (· ≤ ·) H₀)
    (hij : i ≠ j) {h h' : ι → ℕ} (hh' : h' ∈ H₀)
    (hD : h + Pi.single j 1 ∈ defect (up H₀) (Pi.single i t) (Pi.single j 1))
    {m : ℕ} (hm0 : 0 < m) (heq : h + Pi.single j 1 + Pi.single i m = h' + Pi.single i t) :
    False := by sorry

-- Prove2me | Theorems.hex_38.hex_9f.Thm_Erdos274_DivisorWeight_vec_le_iff
-- name    : Erdos274.DivisorWeight.vec_le_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:07:40.286945+00:00
-- url     : https://prove2.me/theorems/389f3c0d-f6a5-5944-a0d1-998e3aa53289
-- title:
--   Divisor Weight: vec le iff
-- statement:
--   **Divisibility is the order on exponent vectors.**
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L104-L116
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L104-L116

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.DivisorWeight
open Set ExpWeight ApexCharging GeometricShadow
open scoped ENNReal NNReal
variable {ι : Type*}
variable {q : ι → ℕ}

theorem Erdos274.DivisorWeight.vec_le_iff {a b : ℕ} (ha : Smooth q a) (hb : b ≠ 0) : vec q a ≤ vec q b ↔ a ∣ b := by sorry

-- Prove2me | Theorems.hex_0c.hex_a0.Thm_Erdos274_DivisorWeight_w_vec
-- name    : Erdos274.DivisorWeight.w_vec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:19:21.051846+00:00
-- url     : https://prove2.me/theorems/0ca0d8fd-40e1-4ac3-a995-787a8b748ff5
-- title:
--   Divisor Weight: w vec
-- statement:
--   **`w(v(d)) = 1/d`.**
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L262-L264
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L262-L264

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
variable [Fintype ι]
variable (hq : ∀ i, (q i).Prime)
include hq
variable (hqi : Function.Injective q)
include hqi

theorem Erdos274.DivisorWeight.w_vec {d : ℕ} (hd : Smooth q d) :
    w (ratio q) (vec q d) = ((((d : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by sorry

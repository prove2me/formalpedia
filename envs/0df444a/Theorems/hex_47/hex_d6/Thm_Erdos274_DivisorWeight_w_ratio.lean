-- Prove2me | Theorems.hex_47.hex_d6.Thm_Erdos274_DivisorWeight_w_ratio
-- name    : Erdos274.DivisorWeight.w_ratio
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:08:31.804531+00:00
-- url     : https://prove2.me/theorems/47d6f911-69dd-4c74-9ec6-e79c98b42b53
-- title:
--   Divisor Weight: w ratio
-- statement:
--   The weight in `ℝ≥0`: `w(b) = 1/∏ qᵢ^{bᵢ}`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L255-L259
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L255-L259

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
omit hq hqi

theorem Erdos274.DivisorWeight.w_ratio (b : ι → ℕ) :
    w (ratio q) b = ((((∏ i, q i ^ b i : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by sorry

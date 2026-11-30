-- Prove2me | Theorems.hex_1a.hex_bb.Thm_Erdos274_DivisorWeight_up_inter_fib
-- name    : Erdos274.DivisorWeight.up_inter_fib
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:08:52.717999+00:00
-- url     : https://prove2.me/theorems/1abb31f3-adc3-453e-8b88-aea320205613
-- title:
--   Divisor Weight: up inter fib
-- statement:
--   A point of a fibre dominates a head exactly when the fibre's label does.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L373-L400
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L373-L400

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

theorem Erdos274.DivisorWeight.up_inter_fib {n e : ℕ} (hn : Smooth q n) (he : e ∣ n) (H : Finset ℕ)
    (hH : ∀ h ∈ H, h ∣ n) :
    up (H.image (vec q) : Set (ι → ℕ)) ∩ fib (vec q n) (vec q e) =
      if ∃ h ∈ H, h ∣ e then fib (vec q n) (vec q e) else ∅ := by sorry

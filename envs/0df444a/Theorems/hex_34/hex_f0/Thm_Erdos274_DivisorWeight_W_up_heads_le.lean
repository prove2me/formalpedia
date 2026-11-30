-- Prove2me | Theorems.hex_34.hex_f0.Thm_Erdos274_DivisorWeight_W_up_heads_le
-- name    : Erdos274.DivisorWeight.W_up_heads_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:09:02.468787+00:00
-- url     : https://prove2.me/theorems/34f00192-801d-56ce-a99b-954f2d84a193
-- title:
--   Divisor Weight: W up heads le
-- statement:
--   **Lemma O, untruncated, as an inequality**: a divisor-mass bound
--   `μ(D({n/h})) ≤ N` gives `W(up v(H)) ≤ Π·N/n`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L429-L433
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L429-L433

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
variable (hq : ∀ i, (q i).Prime) (hqi : Function.Injective q)
include hq hqi

theorem Erdos274.DivisorWeight.W_up_heads_le {n N : ℕ} (hn : Smooth q n) (H : Finset ℕ) (hH : ∀ h ∈ H, h ∣ n)
    (hμ : divisorMass (H.image (n / ·)) ≤ N) :
    W (ratio q) (up (H.image (vec q) : Set (ι → ℕ))) ≤ (PiN q : ℝ≥0∞) * N / n := by sorry

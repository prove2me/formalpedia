-- Prove2me | Theorems.hex_0c.hex_33.Thm_Erdos274_ApexCharging_charging
-- name    : Erdos274.ApexCharging.charging
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:38.453248+00:00
-- url     : https://prove2.me/theorems/0c33c42b-6ea0-59f2-a429-e2a10c3c8b79
-- title:
--   Apex Charging: charging
-- statement:
--   **The charging lemma.**  Let `Z₇` be the exact-7 apexes of the minimal heads
--   outside `A`, and `Z₈` the exact-8 apexes of those outside `B`.  Every exact-7
--   apex in `𝒟` carries a whole block of `t` points of `𝒟`, of mass `β·w(apex)`
--   with `β = ∑_{m<t} rᵢ^m`; the blocks are disjoint, and they miss the exact-8
--   apexes in `𝒟` that are not exact-7 apexes.  So
--
--       β·W(Z₇ ∩ 𝒟) + W((Z₈ ∖ Z₇) ∩ 𝒟) ≤ W(𝒟).
--
--   At `p = 7`, `β = 1 + 1/2 + 1/4 = 7/4`, which is Sol's constant.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L337-L404
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L337-L404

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
variable [Fintype ι]

theorem Erdos274.ApexCharging.charging (r : ι → ℝ≥0∞) {H₀ A B : Finset (ι → ℕ)}
    (hH₀ : IsAntichain (· ≤ ·) (H₀ : Set (ι → ℕ))) (hij : i ≠ j) :
    (∑ m ∈ Finset.range t, r i ^ m)
        * W r (((H₀ \ A).image (· + Pi.single j 1) : Finset (ι → ℕ))
            ∩ defect (up H₀) (Pi.single i t) (Pi.single j 1))
      + W r ((((H₀ \ B).image (· + Pi.single i t) : Finset (ι → ℕ)) \
            ((H₀ \ A).image (· + Pi.single j 1) : Finset (ι → ℕ)))
            ∩ defect (up H₀) (Pi.single i t) (Pi.single j 1))
      ≤ W r (defect (up H₀) (Pi.single i t) (Pi.single j 1)) := by sorry

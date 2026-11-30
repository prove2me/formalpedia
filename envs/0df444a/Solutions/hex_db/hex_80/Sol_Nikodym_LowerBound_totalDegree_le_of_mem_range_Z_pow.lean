-- Prove2me | solution 1 for Nikodym.LowerBound.totalDegree_le_of_mem_range_Z_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:44.377003+00:00
-- url     : https://prove2.me/submissions/ab0fbd46-206e-4706-a987-e510d9fcccdc

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Theorems.hex_8b.hex_5e.Thm_Nikodym_LowerBound_totalDegree_Z_le

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
open scoped Pointwise
variable {K : Type*} [Field K] {d : ℕ}
variable {g : Fin d → Polynomial K} {q : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (hdeg : ∀ i, (g i).natDegree = q) (n : ℕ) :
    ∀ p ∈ (Set.range (Z g)) ^ n, p.totalDegree ≤ q * n := by
  induction n with
  | zero =>
    intro p hp
    rw [pow_zero, Set.mem_one] at hp
    rw [hp, totalDegree_one]
    exact Nat.zero_le _
  | succ n ih =>
    intro p hp
    rw [pow_succ, Set.mem_mul] at hp
    obtain ⟨x, hx, y, ⟨i, rfl⟩, rfl⟩ := hp
    have h1 := totalDegree_mul x (Z g i)
    have h2 := ih x hx
    have h3 := totalDegree_Z_le hdeg i
    rw [Nat.mul_succ]
    omega
end Nikodym.LowerBound

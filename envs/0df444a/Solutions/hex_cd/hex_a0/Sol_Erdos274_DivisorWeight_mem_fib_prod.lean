-- Prove2me | solution 1 for Erdos274.DivisorWeight.mem_fib_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:27:44.531208+00:00
-- url     : https://prove2.me/submissions/7d530bcc-ff2e-453a-8ad2-340e5bf4e046

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Theorems.hex_4c.hex_f6.Thm_Erdos274_DivisorWeight_vec_prod_pow
public import Theorems.hex_a4.hex_78.Thm_Erdos274_DivisorWeight_prod_pow_vec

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
namespace Erdos274.DivisorWeight
theorem _root_.solution {n : ℕ} (hn : Smooth q n) (z : ι → ℕ) :
    (∏ i, q i ^ min (z i) (vec q n i)) ∈ n.divisors ∧
      z ∈ fib (vec q n) (vec q (∏ i, q i ^ min (z i) (vec q n i))) := by
  refine ⟨Nat.mem_divisors.mpr ⟨?_, hn.1⟩, ?_⟩
  · conv_rhs => rw [← prod_pow_vec hq hqi hn]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ pow_dvd_pow _ (min_le_right _ _)
  · intro i
    rw [vec_prod_pow hq hqi]
end Erdos274.DivisorWeight

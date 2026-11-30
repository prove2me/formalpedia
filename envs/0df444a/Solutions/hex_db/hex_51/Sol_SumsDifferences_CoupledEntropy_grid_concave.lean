-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.grid_concave
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:38:18.483148+00:00
-- url     : https://prove2.me/submissions/3e3c84bf-d8e7-43b2-ab94-502ff9a3e937

module
public import Mathlib
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Theorems.hex_78.hex_22.Thm_SumsDifferences_CoupledEntropy_isLaw_P
public import Theorems.hex_d9.hex_2a.Thm_SumsDifferences_CoupledEntropy_ent_concave_step
public import Theorems.hex_ba.hex_19.Thm_SumsDifferences_CoupledEntropy_ent_le_ent_mul


set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledEntropy
theorem _root_.solution {μ ν : AddMonoidAlgebra ℝ G} (hμ : IsLaw μ) (hν : IsLaw ν) (i j : ℕ) :
    (ent (P μ ν (i + 2) j) + ent (P μ ν i j) ≤ 2 * ent (P μ ν (i + 1) j)) ∧
    (ent (P μ ν i (j + 2)) + ent (P μ ν i j) ≤ 2 * ent (P μ ν i (j + 1))) ∧
    ent (P μ ν i j) ≤ ent (P μ ν (i + 1) j) ∧ ent (P μ ν i j) ≤ ent (P μ ν i (j + 1)) := by
  have hP := isLaw_P hμ hν i j
  have e1 : μ * μ * P μ ν i j = P μ ν (i + 2) j := by simp only [P, pow_succ]; ring
  have e2 : μ * P μ ν i j = P μ ν (i + 1) j := by simp only [P, pow_succ]; ring
  have e3 : ν * ν * P μ ν i j = P μ ν i (j + 2) := by simp only [P, pow_succ]; ring
  have e4 : ν * P μ ν i j = P μ ν i (j + 1) := by simp only [P, pow_succ]; ring
  have c1 := ent_concave_step hμ hP
  have c2 := ent_concave_step hν hP
  have m1 := ent_le_ent_mul hP hμ
  have m2 := ent_le_ent_mul hP hν
  rw [e1, e2] at c1
  rw [e3, e4] at c2
  rw [mul_comm, e2] at m1
  rw [mul_comm, e4] at m2
  exact ⟨c1, c2, m1, m2⟩
end SumsDifferences.CoupledEntropy

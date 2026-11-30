-- Prove2me | solution 1 for SparseRatInterp.observation_2_13
-- status  : ACCEPTED   (prove)
-- author  : @세리나
-- created : 2026-11-30T11:30:05.994873+00:00
-- url     : https://prove2.me/submissions/e435c701-1a17-4e1b-8433-cee2db853ec9

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator

open MvPolynomial SparseLowFactors.BoundedDeg

open SparseRatInterp in
theorem solution {F : Type} [Field F] (n m q : ℕ)
    (hq : q.Prime) (hmq : m ≤ q) (hq2 : q ≤ 2 * m)
    (α : Fin m → F) (β : Fin n → F) (hα : Function.Injective α) (hβ : Function.Injective β)
    (k : Fin n) :
    (ksGen n m q α β k).totalDegree ≤ (m - 1) + (n - 1) + 1 + (q - 1) ∧
      (m - 1) + (n - 1) + 1 + (q - 1) < 3 * m + n := by
  have basisBound {r : ℕ} (nodes : Fin r → F) (i : Fin r) (v : Fin 4) :
      (Polynomial.aeval (X v : MvPolynomial (Fin 4) F)
        (Lagrange.basis Finset.univ nodes i)).totalDegree ≤ r - 1 := by
    rw [Lagrange.basis, map_prod]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := by
        apply Finset.sum_le_sum
        intro j _
        simp only [Lagrange.basisDivisor, map_mul, map_sub,
          Polynomial.aeval_X, Polynomial.aeval_C]
        change (C (nodes i - nodes j)⁻¹ * (X v - C (nodes j)) :
          MvPolynomial (Fin 4) F).totalDegree ≤ 1
        refine (totalDegree_mul _ _).trans ?_
        simpa only [totalDegree_C, zero_add, totalDegree_X] using
          (totalDegree_sub_C_le (X v : MvPolynomial (Fin 4) F) (nodes j))
      _ = r - 1 := by simp [Finset.card_erase_of_mem]
  have linearBound : ((X 3 : MvPolynomial (Fin 4) F) - 1).totalDegree ≤ 1 := by
    simpa only [totalDegree_X, totalDegree_one, Nat.max_zero] using
      (totalDegree_sub (X 3 : MvPolynomial (Fin 4) F) 1)
  have middleBound :
      (1 + Polynomial.aeval (X 2 : MvPolynomial (Fin 4) F)
        (Lagrange.basis Finset.univ β k) * (X 3 - 1)).totalDegree ≤ n - 1 + 1 := by
    refine (totalDegree_add _ _).trans ?_
    rw [totalDegree_one, Nat.zero_max]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (basisBound β k 2) linearBound)
  constructor
  · unfold ksGen
    apply totalDegree_finsetSum_le
    intro i _
    have powerBound :
        ((X 0 : MvPolynomial (Fin 4) F) ^
          (((i : ℕ) + 1) ^ ((k : ℕ) + 1) % q)).totalDegree ≤ q - 1 := by
      rw [totalDegree_X_pow]
      have h := Nat.mod_lt (((i : ℕ) + 1) ^ ((k : ℕ) + 1)) hq.pos
      omega
    simpa only [Nat.add_assoc] using
      (totalDegree_mul _ _).trans
        (Nat.add_le_add ((totalDegree_mul _ _).trans
          (Nat.add_le_add (basisBound α i 1) middleBound)) powerBound)
  · have hqpos := hq.pos
    have hn := k.isLt
    omega

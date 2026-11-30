-- Prove2me | solution 1 for MetricSelfDualCompletion.Completion.Host.AG.gram_tensor_inv
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:57:25.334274+00:00
-- url     : https://prove2.me/submissions/6232b63d-4c01-4249-8959-2c9009a6bcd3

import Mathlib
namespace GramTensorInv
def Jn (i j : Fin 16) : ℕ := (if (i : ℕ) + (j : ℕ) = 15 then 1 else 0) + (if (i : ℕ) + (j : ℕ) = 30 then 1 else 0)
def Jin (i j : Fin 16) : ℕ := (if (i : ℕ) + (j : ℕ) = 15 then 1 else 0) + (if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else 0)
theorem nat_level : ∀ i k : Fin 16, (∑ j : Fin 16, Jn i j * Jin j k) % 2 = if i = k then 1 else 0 := by
  decide
theorem level {K : Type} [Field K] [CharP K 2] (i k : Fin 16) :
    ∑ j : Fin 16, ((Jn i j : ℕ) : K) * ((Jin j k : ℕ) : K) = if i = k then 1 else 0 := by
  have h1 : ∑ j : Fin 16, ((Jn i j : ℕ) : K) * ((Jin j k : ℕ) : K) =
      (((∑ j : Fin 16, Jn i j * Jin j k) : ℕ) : K) := by push_cast; rfl
  rw [h1, CharP.cast_eq_mod K 2, nat_level]
  split_ifs <;> simp
theorem castJ {K : Type} [Field K] (i j : Fin 16) :
    ((if (i : ℕ) + (j : ℕ) = 15 then 1 else 0) + (if (i : ℕ) + (j : ℕ) = 30 then 1 else 0) : K) =
      ((Jn i j : ℕ) : K) := by
  unfold Jn; push_cast; split_ifs <;> simp
theorem castJi {K : Type} [Field K] (i j : Fin 16) :
    ((if (i : ℕ) + (j : ℕ) = 15 then 1 else 0) + (if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else 0) : K) =
      ((Jin i j : ℕ) : K) := by
  unfold Jin; push_cast; split_ifs <;> simp
end GramTensorInv
open GramTensorInv in
theorem solution {K : Type} [Field K] [CharP K 2] (h : ℕ) (a c : Fin h → Fin 16) :
    ∑ b : Fin h → Fin 16,
      (∏ r, (((if (a r : ℕ) + (b r : ℕ) = 15 then 1 else 0) +
          (if (a r : ℕ) + (b r : ℕ) = 30 then 1 else 0) : K))) *
      (∏ r, (((if (b r : ℕ) + (c r : ℕ) = 15 then 1 else 0) +
          (if (b r : ℕ) = 0 ∧ (c r : ℕ) = 0 then 1 else 0) : K))) =
      if a = c then 1 else 0 := by
  simp_rw [castJ, castJi, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun r j => ((Jn (a r) j : ℕ) : K) * ((Jin j (c r) : ℕ) : K))]
  simp_rw [level]
  by_cases hac : a = c
  · subst hac; simp
  · rw [if_neg hac]
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hac
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

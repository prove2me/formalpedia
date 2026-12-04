-- Prove2me | solution 1 for ContinualHardness.Linear.lemma_A_6
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T04:21:45.80195+00:00
-- url     : https://prove2.me/submissions/557e65d9-8650-448b-bd2b-7bcf9c540f7a

import Mathlib
import Definitions.hex_f9.hex_87.Def_ContinualHardness_Linear_Dataset
import Definitions.hex_d7.hex_59.Def_ContinualHardness_Linear_Dict

open ContinualHardness.Linear

namespace CHAux

theorem acc_dict (ε σ : ℝ) (T M : ℕ) (t : Fin T) (f : (Fin T × Fin M → ℝ) → ℤ) :
    acc (dictData ε σ T M t) f =
      ∑ a : Fin T × Fin M → Fin 3, ∑ b : Bool,
        if f (dictPoint σ t a b) = labelOf b then dictWeight ε t a / 2 else 0 := by
  unfold acc dictData
  obtain ⟨H, hH⟩ : ∃ H : (Fin T × Fin M → ℝ) × ℤ → ℝ → ℝ,
      H = fun p a => if f p.1 = p.2 then a else 0 := ⟨_, rfl⟩
  have h0 : ∀ p : (Fin T × Fin M → ℝ) × ℤ, H p 0 = 0 := fun p => by rw [hH]; simp
  have hadd : ∀ (p : (Fin T × Fin M → ℝ) × ℤ) (x y : ℝ), H p (x + y) = H p x + H p y :=
    fun p x y => by rw [hH]; dsimp only; split_ifs <;> simp
  rw [← hH, (Finsupp.sum_finset_sum_index (h := H) h0 hadd).symm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(Finsupp.sum_finset_sum_index (h := H) h0 hadd).symm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finsupp.sum_single_index (h0 _), hH]

theorem weight_sum (ε : ℝ) (T M : ℕ) (t : Fin T) :
    ∑ a : Fin T × Fin M → Fin 3, dictWeight ε t a = 1 := by
  unfold dictWeight
  rw [← Fintype.prod_sum (fun (k : Fin T × Fin M) (x : Fin 3) =>
    if k.1 = t then (if x = 0 then (1 : ℝ) else 0) else dictProb ε T x)]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [Fin.sum_univ_three]
  by_cases hk : k.1 = t
  · simp [hk]
  · simp only [if_neg hk, dictProb]
    simp
    ring

theorem lin_form (σ : ℝ) (T M : ℕ) (t : Fin T) (r : Fin T × Fin M → ℝ)
    (a : Fin T × Fin M → Fin 3) (b : Bool) :
    ∑ k, r k * dictPoint σ t a b k =
      (labelOf b : ℝ) * ∑ j : Fin M, r (t, j) +
        ∑ k : Fin T × Fin M, if k.1 = t then 0 else r k * dictVal σ (a k) := by
  have h1 : ∑ k : Fin T × Fin M, (if k.1 = t then r k else 0) = ∑ j : Fin M, r (t, j) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single t]
    · exact Finset.sum_congr rfl fun j _ => if_pos rfl
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ => if_neg hi
    · intro h
      exact absurd (Finset.mem_univ t) h
  rw [← h1, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold dictPoint
  by_cases hk : k.1 = t
  · simp only [if_pos hk]
    ring
  · simp only [if_neg hk]
    ring

end CHAux

theorem solution (ε σ : ℝ) (T M : ℕ) (hε : 0 < ε) (hεT : ε ≤ T) (hσ : 0 < σ)
    (r : Fin T × Fin M → ℝ) (c : ℝ) (t : Fin T)
    (hacc : acc (dictData ε σ T M t) (linClf r c) ≠ 1 / 2) :
    ∑ j : Fin M, r (t, j) ≠ 0 := by
  intro hB
  apply hacc
  rw [CHAux.acc_dict]
  have hterm : ∀ (a : Fin T × Fin M → Fin 3),
      (∑ b : Bool, if linClf r c (dictPoint σ t a b) = labelOf b then dictWeight ε t a / 2 else 0)
        = dictWeight ε t a / 2 := by
    intro a
    have hval : ∀ b : Bool, linClf r c (dictPoint σ t a b) =
        sgn ((∑ k : Fin T × Fin M, if k.1 = t then 0 else r k * dictVal σ (a k)) + c) := by
      intro b
      unfold linClf
      rw [CHAux.lin_form, hB, mul_zero, zero_add]
    rw [Fintype.sum_bool, hval true, hval false]
    unfold sgn labelOf
    split_ifs <;> simp_all
  simp only [hterm]
  rw [← Finset.sum_div, CHAux.weight_sum ε T M t]

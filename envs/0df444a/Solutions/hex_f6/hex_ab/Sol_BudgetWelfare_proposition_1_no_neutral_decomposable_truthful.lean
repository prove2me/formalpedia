-- Prove2me | solution 1 for BudgetWelfare.proposition_1_no_neutral_decomposable_truthful
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-19T00:24:39.271642+00:00
-- url     : https://prove2.me/submissions/76e7c63f-d935-4da3-8987-6688f7a61e2b

import Mathlib
import Definitions.hex_6a.hex_27.Def_BudgetWelfare_Axioms
import Definitions.hex_ba.hex_32.Def_BudgetWelfare_Decomposable

open BudgetWelfare

namespace P2BW1

noncomputable def v1 : stdSimplex ℝ (Fin 3) :=
  ⟨![1/2, 1/2, 0], fun x => by fin_cases x <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
noncomputable def v2 : stdSimplex ℝ (Fin 3) :=
  ⟨![1/3, 1/3, 1/3], fun x => by fin_cases x <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
noncomputable def v1' : stdSimplex ℝ (Fin 3) :=
  ⟨![5/12, 7/24, 7/24], fun x => by fin_cases x <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩

noncomputable def P0 : Profile 2 3 := ![v1, v2]
noncomputable def P1 : Profile 2 3 := Function.update P0 0 v1'

lemma key {n m : ℕ} {P : Profile n m} {a : Fin m → ℝ} {c : Fin n → Fin m → ℝ}
    (hc : IsContribution P a c) (i : Fin n) (j : Fin m) : c i j = 0 ∨ a j ≤ vote P i j := by
  rcases (hc.1 i j).1.eq_or_lt with h | h
  · exact Or.inl h.symm
  · exact Or.inr (hc.2.2.2 i j h)

end P2BW1

open P2BW1

theorem solution (A : Mechanism) (hA : IsMechanism A)
    (hneutral : Neutral A) (hdec : Decomposable A) : ¬ Truthful A := by
  intro hT
  -- Step 1
  have hsym0 : P0.permAlt (Equiv.swap 0 1) = P0 := by
    funext i; apply Subtype.ext; funext j
    fin_cases i <;> fin_cases j <;> simp [Profile.permAlt, vote, P0, v1, v2, Equiv.swap_apply_def]
  have hsym1 : P1.permAlt (Equiv.swap 1 2) = P1 := by
    funext i; apply Subtype.ext; funext j
    fin_cases i <;> fin_cases j <;>
      simp [Profile.permAlt, vote, P1, P0, v1', v2, Function.update, Equiv.swap_apply_def]
  have n0 := congrFun (hneutral 2 3 (by norm_num) (by norm_num) P0 (Equiv.swap 0 1)) 0
  have n1 := congrFun (hneutral 2 3 (by norm_num) (by norm_num) P1 (Equiv.swap 1 2)) 1
  rw [hsym0] at n0
  rw [hsym1] at n1
  simp [Equiv.swap_apply_def] at n0 n1
  obtain ⟨c, hc⟩ := hdec 2 3 (by norm_num) (by norm_num) P0
  obtain ⟨d, hd⟩ := hdec 2 3 (by norm_num) (by norm_num) P1
  have hs0 := (hA 2 3 (by norm_num) (by norm_num) P0).2
  have hs1 := (hA 2 3 (by norm_num) (by norm_num) P1).2
  simp only [Fin.sum_univ_three] at hs0 hs1
  have cs := hc.2.1; have ca := hc.2.2.1
  have ds := hd.2.1; have da := hd.2.2.1
  simp only [Fin.sum_univ_three, Fin.sum_univ_two] at cs ca ds da
  have c0 := fun i j => (hc.1 i j).1
  have d0 := fun i j => (hd.1 i j).1
  have k10 := key hc 1 0; have k11 := key hc 1 1; have k12 := key hc 1 2; have k02 := key hc 0 2
  have l01 := key hd 0 1; have l02 := key hd 0 2; have l00 := key hd 0 0; have l10 := key hd 1 0
  have w10 : vote P0 1 0 = 1/3 := by simp [vote, P0, v2]
  have w11 : vote P0 1 1 = 1/3 := by simp [vote, P0, v2]
  have w12 : vote P0 1 2 = 1/3 := by simp [vote, P0, v2]
  have w02 : vote P0 0 2 = 0 := by simp [vote, P0, v1]
  have x01 : vote P1 0 1 = 7/24 := by simp [vote, P1, v1']
  have x02 : vote P1 0 2 = 7/24 := by simp [vote, P1, v1']
  have x00 : vote P1 0 0 = 5/12 := by simp [vote, P1, v1']
  have x10 : vote P1 1 0 = 1/3 := by simp [vote, P1, P0, v2, Function.update]
  rw [w10] at k10; rw [w11] at k11; rw [w12] at k12; rw [w02] at k02
  rw [x01] at l01; rw [x02] at l02; rw [x00] at l00; rw [x10] at l10
  have cs0 := cs 0; have cs1 := cs 1; have ds0 := ds 0; have ds1 := ds 1
  have ca0 := ca 0; have ca1 := ca 1; have ca2 := ca 2
  have da0 := da 0; have da1 := da 1; have da2 := da 2
  norm_num at cs0 cs1 ds0 ds1
  have e00 := c0 0 0; have e01 := c0 0 1; have e02 := c0 0 2
  have e10 := c0 1 0; have e11 := c0 1 1; have e12 := c0 1 2
  have f00 := d0 0 0; have f01 := d0 0 1; have f02 := d0 0 2
  have f10 := d0 1 0; have f11 := d0 1 1; have f12 := d0 1 2
  have a0 : A P0 0 = 1/3 := by
    rcases k10 with h1 | h1 <;> rcases k11 with h2 | h2 <;> rcases k12 with h3 | h3 <;>
      rcases k02 with h4 | h4 <;> linarith
  have a1 : A P0 1 = 1/3 := by linarith
  have a2 : A P0 2 = 1/3 := by linarith
  have b0 : A P1 0 = 5/12 := by
    rcases l01 with h1 | h1 <;> rcases l02 with h2 | h2 <;> rcases l00 with h3 | h3 <;>
      rcases l10 with h4 | h4 <;> linarith
  have b1 : A P1 1 = 7/24 := by linarith
  have b2 : A P1 2 = 7/24 := by linarith
  have ht := hT 2 3 (by norm_num) (by norm_num) P0 0 v1'
  have : Function.update P0 0 v1' = P1 := rfl
  rw [this] at ht
  have y0 : vote P0 0 0 = 1/2 := by simp [vote, P0, v1]
  have y1 : vote P0 0 1 = 1/2 := by simp [vote, P0, v1]
  simp only [utility, overlap, Fin.sum_univ_three, a0, a1, a2, b0, b1, b2, y0, y1, w02] at ht
  norm_num [min_def] at ht

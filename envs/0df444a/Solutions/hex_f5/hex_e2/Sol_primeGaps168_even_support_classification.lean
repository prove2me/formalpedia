-- Prove2me | solution 1 for primeGaps168_even_support_classification
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T13:53:49.129849+00:00
-- url     : https://prove2.me/submissions/aa463703-7ae3-4825-ad09-c9d2697eaa88

import Mathlib
open Finset

/- Support geometry for even-dimensional factor lists in Li's sieve. -/
theorem solution (m : ℕ) (hm : 2 ≤ m) (a l : ℝ)
    (hl : 0 ≤ l) (hlarge : a < ((m+1 : ℕ) : ℝ) * l)
    (hmax : (2*(m:ℝ)) * (a - ((m-1 : ℕ) : ℝ) * l) < 1)
    (z : Fin (2*m) → ℝ) (hz : ∑ i, z i = 1) (hfloor : ∀ i, l ≤ z i)
    (hs : ∀ D : Finset (Fin (2*m)), (∑ i ∈ D, z i) < a ∨ 1-a < ∑ i ∈ D, z i) :
    ∃ i, (∀ j, z j ≤ z i) ∧
      (∀ D : Finset (Fin (2*m)), (∑ j ∈ D, z j) < a ↔
        D.card < m ∨ (D.card = m ∧ i ∉ D)) ∧
      (m:ℝ) * (1-z i) < ((2*m-1 : ℕ) : ℝ) * a := by
  have hn : (univ : Finset (Fin (2*m))).Nonempty := by
    rw [← card_pos,card_univ,Fintype.card_fin]; omega
  obtain ⟨i,_,top⟩ := exists_max_image univ z hn
  have hi (j) := top j (mem_univ j)
  have lower (D : Finset (Fin (2*m))) : (D.card:ℝ)*l ≤ ∑ j ∈ D, z j := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=D) (fun j _ => hfloor j)
  have mx : a - ((m-1:ℕ):ℝ) * l < z i := by
    by_contra! h
    have hu := sum_le_sum (s:=univ) (fun j _ => (hi j).trans h)
    rw [hz,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at hu
    exact hmax.not_ge hu
  have big (D : Finset (Fin (2*m))) (hd : m < D.card ∨ (D.card = m ∧ i ∈ D)) :
      a < ∑ j ∈ D, z j := by
    rcases hd with h | ⟨h,hiD⟩
    · exact hlarge.trans_le ((mul_le_mul_of_nonneg_right (by exact_mod_cast h :
        ((m+1:ℕ):ℝ) ≤ D.card) hl).trans (lower D))
    · have hlow := lower (D.erase i)
      rw [card_erase_of_mem hiD,h] at hlow
      rw [← sum_erase_add _ _ hiD]
      linarith
  have iffD (D : Finset (Fin (2*m))) :
      (∑ j ∈ D, z j) < a ↔ D.card < m ∨ (D.card = m ∧ i ∉ D) := by
    constructor
    · intro h
      by_contra h'
      exact (big D (by by_cases hiD : i ∈ D <;> simp [hiD] at h' ⊢ <;> omega)).not_ge h.le
    · intro h
      have hb := big Dᶜ (by
        rw [card_compl,Fintype.card_fin,mem_compl]
        rcases h with h | ⟨h,h2⟩
        · left; omega
        · exact Or.inr ⟨by omega,h2⟩)
      exact (hs D).resolve_right (by linarith [(sum_add_sum_compl D z).trans hz])
  refine ⟨i,hi,iffD,?_⟩
  let S := univ.erase i
  have hc : S.card = 2*m-1 := by simp [S]
  have hS : ∑ k ∈ S, z k = 1-z i := by
    exact eq_sub_of_add_eq ((sum_erase_add univ z (mem_univ i)).trans hz)
  obtain ⟨j,hj,hjmax⟩ := exists_max_image S z (card_pos.mp (by omega))
  have hav := sum_le_sum hjmax
  rw [hS,sum_const,hc,nsmul_eq_mul] at hav
  let T := S.erase j
  have ht : T.card = 2*m-2 := by rw [show T = S.erase j from rfl,card_erase_of_mem hj,hc]; omega
  obtain ⟨A,hA,hca⟩ := exists_subset_card_eq (show m-1 ≤ T.card by omega)
  have pair (U : Finset (Fin (2*m))) (hu : U ⊆ T) (hcU : U.card = m-1) :
      z j + ∑ k ∈ U, z k < a := by
    have hjU : j ∉ U := fun h => notMem_erase j S (hu h)
    rw [← sum_insert hjU]
    apply (iffD _).mpr
    refine Or.inr ⟨by rw [card_insert_of_notMem hjU,hcU]; omega,?_⟩
    intro he
    have hsub : insert j U ⊆ S := insert_subset hj (hu.trans (erase_subset _ _))
    exact notMem_erase i univ (hsub he)
  have left := pair A hA hca
  have right := pair (T \ A) sdiff_subset (by rw [card_sdiff_of_subset hA,ht,hca]; omega)
  have hh : (∑ k ∈ T, z k) + z j = 1 - z i := (sum_erase_add S z hj).trans hS
  have both : (1-z i) + z j < 2*a := by linarith [sum_sdiff hA (f:=z)]
  have he : ((2*m-1:ℕ):ℝ) + 1 = 2*(m:ℝ) := by
    exact_mod_cast (show 2*m-1+1 = 2*m by omega)
  have hp : (0:ℝ) < ((2*m-1:ℕ):ℝ) := by exact_mod_cast (show 0 < 2*m-1 by omega)
  linarith [mul_lt_mul_of_pos_left both hp, congrArg (fun r : ℝ => r*(1-z i)) he]

-- Prove2me | solution 1 for DelegUnique.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T15:09:38.270271+00:00
-- url     : https://prove2.me/submissions/d7a8211d-7179-485d-aa6e-e16c87f62a7a

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE
import Definitions.hex_b6.hex_34.Def_DelegUnique_IsEnforcementGame
namespace DelegUnique

/-- **Lemma 3.1** (arXiv:2602.21470v1, p. 13). In an enforcement game `H = (A, v)` the
self-enforcing profile `a*` is the unique IRCP: `IRCP(H) = {δ_{a*}}`. -/
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (v : ι → (∀ i, A i) → ℝ) (aStar : ∀ i, A i) (hv : IsEnforcementGame v aStar) :
    IRCP v = {pureDist aStar} := by
  rcases hv with ⟨h0, hge, hlt⟩
  ext μ
  simp only [IRCP, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hμ, hguar⟩
    have hexp0 : ∀ i, 0 ≤ expU v μ i := by
      intro i
      refine hguar i (pureLottery (aStar i)) 0 ⟨?_, ?_⟩
      · refine ⟨fun b => by simp only [pureLottery]; split_ifs <;> norm_num, ?_⟩
        simp [pureLottery]
      · intro a
        simp only [mixedAgainst, pureLottery, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact hge i a
    have hsum0 : 0 ≤ ∑ a, μ a * ∑ i, v i a := by
      have : ∑ i, expU v μ i = ∑ a, μ a * ∑ i, v i a := by
        simp only [expU]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
      rw [← this]
      exact Finset.sum_nonneg fun i _ => hexp0 i
    have hterm : ∀ a, μ a * ∑ i, v i a ≤ 0 := by
      intro a
      by_cases ha : a = aStar
      · subst ha; simp [h0]
      · exact mul_nonpos_of_nonneg_of_nonpos (hμ.1 a) (hlt a ha).le
    have hzero : ∀ a, a ≠ aStar → μ a = 0 := by
      intro a ha
      by_contra hne
      have hpos : 0 < μ a := lt_of_le_of_ne (hμ.1 a) (Ne.symm hne)
      have hlt_a : μ a * ∑ i, v i a < 0 := mul_neg_of_pos_of_neg hpos (hlt a ha)
      have hsum_lt : ∑ b, μ b * ∑ i, v i b < 0 := by
        have := Finset.sum_lt_sum (s := Finset.univ) (f := fun b => μ b * ∑ i, v i b)
          (g := fun _ => (0 : ℝ)) (fun b _ => hterm b) ⟨a, Finset.mem_univ a, hlt_a⟩
        simpa using this
      linarith
    funext a
    simp only [pureDist]
    split_ifs with ha
    · have h1 := hμ.2
      rw [Finset.sum_eq_single aStar (fun b _ hb => hzero b hb) (by simp)] at h1
      rw [ha]; exact h1
    · exact hzero a ha
  · rintro rfl
    refine ⟨⟨fun b => by simp only [pureDist]; split_ifs <;> norm_num, by simp [pureDist]⟩, ?_⟩
    intro i ν c ⟨hν, hmix⟩
    have hexp_eq : expU v (pureDist aStar) i = 0 := by
      simp [expU, pureDist, h0]
    rw [hexp_eq]
    have hle : mixedAgainst v i ν aStar ≤ 0 := by
      refine Finset.sum_nonpos fun b _ => mul_nonpos_of_nonneg_of_nonpos (hν.1 b) ?_
      by_cases hb : b = aStar i
      · subst hb; simp [Function.update_eq_self, h0]
      · set a' := Function.update aStar i b
        have ha' : a' ≠ aStar := by
          intro h; have := congr_fun h i; simp [a'] at this; exact hb this
        have hsum_neg : ∑ j, v j a' < 0 := hlt a' ha'
        have hother : ∀ j, j ≠ i → 0 ≤ v j a' := by
          intro j hj
          have : Function.update a' j (aStar j) = a' := by
            ext k
            by_cases hk : k = j
            · subst hk; simp [a', Function.update_of_ne hj]
            · simp [Function.update_of_ne hk]
          rw [← this]
          exact hge j a'
        have : v i a' ≤ ∑ j, v j a' := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase i, v j a' :=
            Finset.sum_nonneg fun j hj => hother j (Finset.ne_of_mem_erase hj)
          linarith
        linarith
    linarith [hmix aStar]

end DelegUnique


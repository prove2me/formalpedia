-- Prove2me | solution 1 for PosNegVotes.proposition_12_base_ejr_vs_def1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:03:41.367438+00:00
-- url     : https://prove2.me/submissions/8ea0019b-a71b-4e8f-855c-5459a410d854

import Mathlib
import Definitions.hex_66.hex_2f.Def_PosNegVotes_BaseEJR
import Definitions.hex_04.hex_03.Def_PosNegVotes_SymmetricUtility

set_option maxHeartbeats 1600000
open PosNegVotes Finset

private lemma discreteBound {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] (E : Election V C) (S : Finset V) (hs : S.Nonempty)
    (ℓ b : ℕ) (hl : 0 < ℓ) (hc : E.IsBaseCohesive S ℓ)
    (hb : (S.card : ℝ) * (b + (ℓ : ℝ)) ≤ (Fintype.card V : ℝ) * ℓ) :
    let a := (E.commonApproved S).card
    let d := (E.commonDisapproved S).card
    let m := Fintype.card C
    let k := E.k
    ℓ + k ≤ d ∨ (ℓ + b ≤ a + d ∧ (ℓ + m ≤ a + k ∨ ℓ + b ≤ k ∨ ℓ + 2*b ≤ k+d)) := by
  let A := E.commonApproved S
  let D := E.commonDisapproved S
  have hDA : D ⊆ Aᶜ := by
    obtain ⟨i,hi⟩ := hs
    exact fun c h => mem_compl.mpr fun h' => disjoint_left.mp (E.disjoint_AD i)
      ((mem_filter.mp h').2 i hi) ((mem_filter.mp h).2 i hi)
  have hbound (P N : Finset C) (hp : P ⊆ Aᶜ) (hn : N ⊆ A) (hk : P.card ≤ E.k)
      (ht : P.card + N.card ≤ b) :
      ℓ ≤ (D \ P).card + min (A.card - N.card) (E.k - P.card) := by
    have hpA : Disjoint P A := disjoint_left.mpr fun c h => mem_compl.mp (hp h)
    have hf : E.IsFeasibleOutcome (P.disjSum N) := by
      simpa [Election.IsFeasibleOutcome] using And.intro hk (hpA.mono_right hn)
    rcases hc _ hf with ⟨X,hx,hcX,hfX⟩ | h
    · obtain ⟨hxA,hxD⟩ := subset_disjSum.mp hx
      have hr : X.toRight ⊆ D \ P := by
        intro c h
        exact mem_sdiff.mpr ⟨hxD h, fun h' => disjoint_left.mp hfX.2
          (mem_toLeft.mpr (mem_union_left _ (inl_mem_disjSum.mpr h')))
          (mem_toRight.mpr (mem_union_right _ (mem_toRight.mp h)))⟩
      have hleft : X.toLeft ⊆ A \ N := by
        intro c h
        exact mem_sdiff.mpr ⟨hxA h, fun h' => disjoint_left.mp hfX.2
          (mem_toLeft.mpr (mem_union_right _ (mem_toLeft.mp h)))
          (mem_toRight.mpr (mem_union_left _ (inr_mem_disjSum.mpr h')))⟩
      have hcap : P.card + X.toLeft.card ≤ E.k := by
        rw [← card_union_of_disjoint (hpA.mono_right hxA)]
        apply le_trans _ hfX.1
        apply card_le_card
        intro c h
        simpa using h
      have hln := card_le_card hleft
      rw [card_sdiff_of_subset hn] at hln
      rw [← card_toLeft_add_card_toRight] at hcX
      have := card_le_card hr
      omega
    · have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast E.voters_nonempty
      rw [card_disjSum, div_lt_div_iff₀ (by positivity) hn'] at h
      have ht' : (↑(P.card + N.card) : ℝ) ≤ b := by exact_mod_cast ht
      linarith [mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α := ℝ) S.card)]
  let p := min D.card (min b E.k)
  obtain ⟨P,hP,hp⟩ := exists_subset_card_eq (show p ≤ D.card from min_le_left _ _)
  obtain ⟨N,hN,hn⟩ := exists_subset_card_eq (show min A.card (b-p) ≤ A.card from min_le_left _ _)
  have h₁ := hbound P N (hP.trans hDA) hN (by unfold p at *; omega) (by unfold p at *; omega)
  rw [card_sdiff_of_subset hP] at h₁
  let u := min (min b E.k) Aᶜ.card
  have hd := card_le_card hDA
  obtain ⟨U,hpu,hu,hcu⟩ := exists_subsuperset_card_eq (hP.trans hDA)
    (show P.card ≤ u by unfold u p at *; omega) (show u ≤ Aᶜ.card from min_le_right _ _)
  have h₂ := hbound U ∅ hu (empty_subset _ ) (by unfold u at *; omega)
    (by rw [card_empty]; unfold u at *; omega)
  have hdu : (D \ U).card ≤ D.card - P.card := by
    rw [← card_sdiff_of_subset hP]
    exact card_le_card (sdiff_subset_sdiff (Subset.refl _) hpu)
  have ha := A.card_le_univ
  change ℓ + E.k ≤ D.card ∨ (ℓ + b ≤ A.card + D.card ∧
    (ℓ + Fintype.card C ≤ A.card + E.k ∨ ℓ + b ≤ E.k ∨ ℓ + 2*b ≤ E.k+D.card))
  unfold u at hcu
  rw [card_compl] at hcu hd
  unfold p at hp hn
  omega

theorem solution {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] (E : Election V C) (S : Finset V) (ℓ : ℕ) (hS : S.Nonempty)
    (hSV : S ≠ Finset.univ) (hℓ : 0 < ℓ) (hcoh : E.IsBaseCohesive S ℓ)
    (W : Finset C) (hW : W.card = E.k) :
    (∃ i ∈ S, ℓ ≤ E.utility i W) ∨
      (ℓ : ℝ) < (S.card : ℝ) / (Fintype.card V : ℝ) *
          (((E.commonDisapproved S).card : ℝ) + ((min E.k (E.commonApproved S).card : ℕ) : ℝ)) +
        (S.card : ℝ) / ((Fintype.card V : ℝ) - S.card) := by
  let A := E.commonApproved S
  let D := E.commonDisapproved S
  have hs : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
  have hsn : (S.card : ℝ) < Fintype.card V := by
    exact_mod_cast (show S.card < Fintype.card V by simpa using card_lt_card (ssubset_univ_iff.mpr hSV))
  have hn : (0 : ℝ) < Fintype.card V := by linarith
  have hv : 0 < (Fintype.card V : ℝ) - S.card := by linarith
  let r := ((Fintype.card V : ℝ) - S.card) * ℓ / S.card
  have hr : 0 ≤ r := by unfold r; positivity
  let b := ⌊r⌋₊
  have hb : (S.card : ℝ) * (b + (ℓ : ℝ)) ≤ (Fintype.card V : ℝ) * ℓ := by
    have h : (b : ℝ) ≤ r := Nat.floor_le hr
    unfold r at h
    linarith [(le_div_iff₀ hs).mp h]
  have hf : ((Fintype.card V : ℝ) - S.card) * ℓ < ((b : ℝ) + 1) * S.card :=
    (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one r)
  have hd := discreteBound E S hS ℓ b hℓ hcoh hb
  change ℓ + E.k ≤ D.card ∨ (ℓ + b ≤ A.card + D.card ∧
    (ℓ + Fintype.card C ≤ A.card + E.k ∨ ℓ + b ≤ E.k ∨ ℓ + 2*b ≤ E.k+D.card)) at hd
  obtain ⟨i,hi⟩ := hS
  have hneg : D.card ≤ E.utility i W + E.k := by
    have hle : (D \ W).card ≤ E.utility i W := by
      rw [← card_image_of_injective _ (Sum.inr_injective (α := C) (β := C))]
      apply card_le_card
      intro z hz
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
      obtain ⟨hd', hw⟩ := mem_sdiff.mp hc
      exact mem_inter.mpr ⟨inr_mem_disjSum.mpr ((mem_filter.mp hd').2 i hi), inr_mem_disjSum.mpr (mem_compl.mpr hw)⟩
    have := card_le_card (inter_subset_right (s₁ := D) (s₂ := W))
    have := card_sdiff_add_card_inter D W
    omega
  have hpos : A.card + E.k ≤ E.utility i W + Fintype.card C := by
    have hle : (A ∩ W).card ≤ E.utility i W := by
      rw [← card_image_of_injective _ (Sum.inl_injective (α := C) (β := C))]
      apply card_le_card
      intro z hz
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
      obtain ⟨ha,hw⟩ := mem_inter.mp hc
      exact mem_inter.mpr ⟨inl_mem_disjSum.mpr ((mem_filter.mp ha).2 i hi), inl_mem_disjSum.mpr hw⟩
    have := card_union_add_card_inter A W
    have := (A ∪ W).card_le_univ
    omega
  by_cases hw : ℓ ≤ E.utility i W
  · exact Or.inl ⟨i, hi, hw⟩
  right
  have hle : ℓ + b ≤ D.card + min E.k A.card := by omega
  have hle' : (ℓ : ℝ) + b ≤ (D.card : ℝ) + (min E.k A.card : ℕ) := by exact_mod_cast hle
  have hsum := mul_le_mul_of_nonneg_right hle' hs.le
  have hf' : (ℓ : ℝ) < (S.card : ℝ) / Fintype.card V *
      ((D.card : ℝ) + (min E.k A.card : ℕ)) + S.card / (Fintype.card V : ℝ) := by
    rw [div_mul_eq_mul_div, ← add_div, lt_div_iff₀ hn]; linarith
  exact hf'.trans_le (add_le_add le_rfl (div_le_div_of_nonneg_left hs.le hv (by linarith)))

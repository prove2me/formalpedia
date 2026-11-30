-- Prove2me | solution 1 for SATotalCoeffLB.L15.expander_code_agreement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:37:01.298794+00:00
-- url     : https://prove2.me/submissions/9152a3e0-2f02-4cb8-abde-4b4695786469

import Mathlib
set_option linter.unusedSectionVars false
namespace L15B2
open Finset
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable (nbr : ι → Fin 13 → κ)
def cnt (i : ι) (k : κ) : ℕ := (univ.filter fun l : Fin 13 => nbr i l = k).card
def mult (S : Finset ι) (k : κ) : ℕ := ∑ i ∈ S, cnt nbr i k
def nb (S : Finset ι) : Finset κ := S.biUnion fun i => univ.image (nbr i)
def uniq (S : Finset ι) : Finset κ := univ.filter fun k => mult nbr S k = 1
lemma sum_cnt (i : ι) : ∑ k, cnt nbr i k = 13 := by
  unfold cnt
  rw [← Finset.card_eq_sum_card_fiberwise (f := nbr i) (by intro x _; exact mem_univ _)]
  simp
lemma mem_nb {S : Finset ι} {k : κ} : k ∈ nb nbr S ↔ ∃ i ∈ S, ∃ l, nbr i l = k := by
  simp [nb]
lemma cnt_pos {i : ι} {k : κ} : 0 < cnt nbr i k ↔ ∃ l, nbr i l = k := by
  simp [cnt, Finset.card_pos, Finset.Nonempty]
lemma mult_pos {S : Finset ι} {k : κ} : 0 < mult nbr S k ↔ k ∈ nb nbr S := by
  rw [mem_nb]; unfold mult
  rw [Finset.sum_pos_iff]
  simp [cnt_pos]
lemma mult_zero_iff {L : Finset ι} {k : κ} : mult nbr L k = 0 ↔ k ∉ nb nbr L := by
  rw [← mult_pos nbr]; omega
lemma uniq_empty : uniq nbr (∅ : Finset ι) = ∅ := by simp [uniq, mult]
lemma mult_insert {u : ι} {L : Finset ι} (hu : u ∉ L) (k : κ) :
    mult nbr (insert u L) k = cnt nbr u k + mult nbr L k := by
  unfold mult; rw [sum_insert hu]
lemma two_nb_le (S : Finset ι) : 2 * (nb nbr S).card ≤ (uniq nbr S).card + 13 * S.card := by
  have h1 : ∑ k ∈ nb nbr S, mult nbr S k ≤ 13 * S.card := by
    calc ∑ k ∈ nb nbr S, mult nbr S k ≤ ∑ k, mult nbr S k :=
          sum_le_sum_of_subset (subset_univ _)
      _ = ∑ i ∈ S, ∑ k, cnt nbr i k := by unfold mult; rw [Finset.sum_comm]
      _ = 13 * S.card := by simp [sum_cnt, mul_comm]
  have h2 : ∑ k ∈ nb nbr S, 2 ≤
      ∑ k ∈ nb nbr S, (mult nbr S k + if k ∈ uniq nbr S then 1 else 0) := by
    apply sum_le_sum; intro k hk
    have := (mult_pos nbr).2 hk
    by_cases hu : k ∈ uniq nbr S
    · simp only [hu, if_true]; simp [uniq] at hu; omega
    · simp only [hu, if_false]; simp [uniq] at hu; omega
  rw [sum_add_distrib, sum_boole] at h2
  have h3 : ((nb nbr S).filter fun k => k ∈ uniq nbr S).card ≤ (uniq nbr S).card := by
    apply card_le_card; intro k; simp
  simp only [sum_const, smul_eq_mul, Nat.cast_id] at h2
  omega
lemma uniq_lb (D : ℝ)
    (hexp : ∀ S : Finset ι, (S.card : ℝ) ≤ D →
      11 * S.card ≤ (S.biUnion fun i => Finset.univ.image (nbr i)).card)
    (S : Finset ι) (hS : (S.card : ℝ) ≤ D) : 9 * S.card ≤ (uniq nbr S).card := by
  have h1 := hexp S hS; have h2 := two_nb_le nbr S; unfold nb at h2; omega
lemma zmod2_eq_one {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  revert h; revert x; decide
lemma mulVec_eq (H : Matrix κ ι (ZMod 2)) (hH : ∀ k i, H k i = (cnt nbr i k : ZMod 2))
    (x : ι → ZMod 2) (k : κ) :
    H.mulVec x k = ((∑ i ∈ univ.filter (fun i => x i ≠ 0), cnt nbr i k : ℕ) : ZMod 2) := by
  simp only [Matrix.mulVec, dotProduct, hH]
  push_cast
  rw [Finset.sum_filter]
  apply sum_congr rfl; intro i _
  by_cases hx : x i = 0
  · simp [hx]
  · simp [hx, zmod2_eq_one hx]
lemma card_filter_prod {α β : Type} [Fintype α] [Fintype β] (Q : α → β → Prop)
    [∀ a b, Decidable (Q a b)] :
    (univ.filter fun p : α × β => Q p.1 p.2).card = ∑ a, (univ.filter fun b => Q a b).card := by
  rw [card_filter, ← univ_product_univ, sum_product]; apply sum_congr rfl; intro a _; rw [card_filter]
lemma card_filter_prod' {α β : Type} [Fintype α] [Fintype β] (Q : α → β → Prop)
    [∀ a b, Decidable (Q a b)] :
    (univ.filter fun p : α × β => Q p.1 p.2).card = ∑ b, (univ.filter fun a => Q a b).card := by
  rw [card_filter, ← univ_product_univ, sum_product_right]; apply sum_congr rfl; intro a _; rw [card_filter]
end
end L15B2
set_option linter.unusedSectionVars false
namespace L15B2
open Finset
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable (nbr : ι → Fin 13 → κ)
lemma punct (D : ℝ)
    (hexp : ∀ S : Finset ι, (S.card : ℝ) ≤ D →
      11 * S.card ≤ (S.biUnion fun i => Finset.univ.image (nbr i)).card)
    (H : Matrix κ ι (ZMod 2)) (hH : ∀ k i, H k i = (cnt nbr i k : ZMod 2))
    (R' : Finset κ) (L' : Finset ι)
    (hL' : ∀ u ∉ L', (univ.filter fun l => nbr u l ∈ R').card ≤ 4)
    (hN : ∀ i ∈ L', ∀ l, nbr i l ∈ R')
    (x : ι → ZMod 2) (hx : ∀ k ∉ R', H.mulVec x k = 0) :
    (univ.filter fun i => x i ≠ 0 ∧ i ∉ L') = ∅ ∨
      D < ((univ.filter fun i => x i ≠ 0 ∧ i ∉ L').card : ℝ) := by
  set S := univ.filter fun i => x i ≠ 0 ∧ i ∉ L' with hSdef
  by_contra hcon
  push_neg at hcon
  obtain ⟨hne, hle⟩ := hcon
  have hU := uniq_lb nbr D hexp S hle
  have hsub : (uniq nbr S).filter (· ∈ R') ⊆
      ((S ×ˢ (univ : Finset (Fin 13))).filter fun p => nbr p.1 p.2 ∈ R').image
        fun p => nbr p.1 p.2 := by
    intro k hk
    simp only [mem_filter, uniq, mem_univ, true_and] at hk
    obtain ⟨hk1, hk2⟩ := hk
    have : 0 < mult nbr S k := by omega
    obtain ⟨i, hi, l, hl⟩ := (mem_nb nbr).1 ((mult_pos nbr).1 this)
    exact mem_image.2 ⟨(i, l), by simp [hi, hl, hk2], by simp [hl]⟩
  have hcard : ((S ×ˢ (univ : Finset (Fin 13))).filter fun p => nbr p.1 p.2 ∈ R').card
      ≤ 4 * S.card := by
    rw [card_filter, sum_product]
    calc ∑ i ∈ S, ∑ l, (if nbr i l ∈ R' then 1 else 0)
          = ∑ i ∈ S, (univ.filter fun l => nbr i l ∈ R').card := by
            apply sum_congr rfl; intro i _; rw [card_filter]
      _ ≤ ∑ i ∈ S, 4 := sum_le_sum fun i hi => hL' i (by
            rw [hSdef, mem_filter] at hi; exact hi.2.2)
      _ = 4 * S.card := by simp [mul_comm]
  have h1 := (card_le_card hsub).trans (card_image_le.trans hcard)
  have hSpos : 0 < S.card := card_pos.2 hne
  have hex : ∃ k ∈ uniq nbr S, k ∉ R' := by
    by_contra hall; push_neg at hall
    have : (uniq nbr S).filter (· ∈ R') = uniq nbr S := filter_true_of_mem hall
    rw [this] at h1; omega
  obtain ⟨k, hk, hkR⟩ := hex
  have h0 := hx k hkR
  rw [mulVec_eq nbr H hH] at h0
  have hsum : ∑ i ∈ univ.filter (fun i => x i ≠ 0), cnt nbr i k = mult nbr S k := by
    unfold mult
    rw [hSdef, ← Finset.sum_filter_add_sum_filter_not (univ.filter fun i => x i ≠ 0)
      (fun i => i ∈ L')]
    have hz : ∑ i ∈ (univ.filter fun i => x i ≠ 0).filter (fun i => i ∈ L'), cnt nbr i k = 0 := by
      apply sum_eq_zero; intro i hi
      rw [mem_filter] at hi
      unfold cnt; rw [card_eq_zero, filter_eq_empty_iff]
      intro l _ hl; exact hkR (hl ▸ hN i hi.2 l)
    rw [hz, zero_add, filter_filter]
  simp only [uniq, mem_filter, mem_univ, true_and] at hk
  rw [hsum, hk] at h0
  exact absurd h0 (by decide)
lemma peel (D : ℝ)
    (hexp : ∀ S : Finset ι, (S.card : ℝ) ≤ D →
      11 * S.card ≤ (S.biUnion fun i => Finset.univ.image (nbr i)).card)
    (R0 : Finset κ) (hR0 : (R0.card : ℝ) + 1 ≤ D) :
    ∃ L' : Finset ι, L'.card ≤ R0.card ∧
      ∀ u ∉ L', (univ.filter fun l => nbr u l ∈ R0 ∪ nb nbr L').card ≤ 4 := by
  classical
  set F := (univ : Finset (Finset ι)).filter fun L =>
    ((uniq nbr L) \ R0).card ≤ 8 * L.card ∧ L.card ≤ R0.card with hFdef
  have hF : (∅ : Finset ι) ∈ F := by simp [F, uniq_empty]
  obtain ⟨L, hLF, hmax⟩ := Finset.exists_max_image F card ⟨∅, hF⟩
  simp only [F, mem_filter, mem_univ, true_and] at hLF
  refine ⟨L, hLF.2, ?_⟩
  intro u hu
  by_contra hgt; push_neg at hgt
  have hL2c : (insert u L).card = L.card + 1 := card_insert_of_notMem hu
  have hsub : (uniq nbr (insert u L)) \ R0 ⊆ ((uniq nbr L) \ R0) ∪
      ((univ.filter fun l => nbr u l ∉ R0 ∪ nb nbr L).image (nbr u)) := by
    intro k hk
    simp only [mem_sdiff, uniq, mem_filter, mem_univ, true_and] at hk
    obtain ⟨hk1, hk2⟩ := hk
    rw [mult_insert nbr hu] at hk1
    rcases Nat.eq_zero_or_pos (cnt nbr u k) with h0 | hpos
    · apply mem_union_left; simp only [mem_sdiff, uniq, mem_filter, mem_univ, true_and]
      exact ⟨by omega, hk2⟩
    · apply mem_union_right
      have hm : mult nbr L k = 0 := by omega
      obtain ⟨l, hl⟩ := (cnt_pos nbr).1 hpos
      have hkn := (mult_zero_iff nbr).1 hm
      exact mem_image.2 ⟨l, by simp [hl, hk2, hkn], hl⟩
  have himg : ((univ.filter fun l => nbr u l ∉ R0 ∪ nb nbr L).image (nbr u)).card ≤ 8 := by
    refine card_image_le.trans ?_
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin 13)))
      (fun l => nbr u l ∈ R0 ∪ nb nbr L)
    rw [card_univ, Fintype.card_fin] at this
    omega
  have hA : ((uniq nbr (insert u L)) \ R0).card ≤ 8 * (insert u L).card := by
    have := (card_le_card hsub).trans (card_union_le _ _)
    omega
  have hB : (((insert u L).card : ℕ) : ℝ) ≤ D := by
    rw [hL2c]; push_cast
    have : (L.card : ℝ) ≤ R0.card := by exact_mod_cast hLF.2
    linarith
  have hC := uniq_lb nbr D hexp (insert u L) hB
  have hD : (uniq nbr (insert u L)).card ≤ R0.card + ((uniq nbr (insert u L)) \ R0).card := by
    have h1 := card_sdiff_add_card_inter (uniq nbr (insert u L)) R0
    have h2 := card_le_card (inter_subset_right (s₁ := uniq nbr (insert u L)) (s₂ := R0))
    omega
  have hL2F : insert u L ∈ F := by
    simp only [F, mem_filter, mem_univ, true_and]; exact ⟨hA, by omega⟩
  have := hmax (insert u L) hL2F
  omega
end
end L15B2
set_option linter.unusedSectionVars false
namespace L15B2
open Finset
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable (nbr : ι → Fin 13 → κ)
theorem agree_main (D : ℝ) (hD : 2 ≤ D)
    (hexp : ∀ S : Finset ι, (S.card : ℝ) ≤ D →
      11 * S.card ≤ (S.biUnion fun i => Finset.univ.image (nbr i)).card)
    (hdeg : ∀ k : κ, (univ.filter fun p : ι × Fin 13 => nbr p.1 p.2 = k).card ≤ 78)
    (H : Matrix κ ι (ZMod 2)) (hH : ∀ k i, H k i = (cnt nbr i k : ZMod 2))
    (w₁ w₂ : ι → ι → ZMod 2) (h1 : ∀ a, H.mulVec (w₁ a) = 0)
    (h2 : ∀ b, H.mulVec (fun a => w₂ a b) = 0)
    (he : 2028 * ((univ.filter fun p : ι × ι => w₁ p.1 p.2 ≠ w₂ p.1 p.2).card : ℝ) < D ^ 2) :
    ∃ w : ι → ι → ZMod 2, (∀ a, H.mulVec (w a) = 0) ∧ (∀ b, H.mulVec (fun a => w a b) = 0) ∧
      (((univ.filter fun a => w₁ a ≠ w a).card : ℝ) +
        ((univ.filter fun b => (fun a => w₂ a b) ≠ (fun a => w a b)).card : ℝ)) * D
        ≤ 1015 * ((univ.filter fun p : ι × ι => w₁ p.1 p.2 ≠ w₂ p.1 p.2).card : ℝ) := by
  obtain ⟨e, he_def⟩ : ∃ e : ℕ, e = (univ.filter fun p : ι × ι => w₁ p.1 p.2 ≠ w₂ p.1 p.2).card :=
    ⟨_, rfl⟩
  rw [← he_def] at he ⊢
  obtain ⟨E, hE⟩ : ∃ E : ι → ι → ZMod 2, ∀ a b, E a b = w₁ a b - w₂ a b := ⟨_, fun _ _ => rfl⟩
  have hEne : ∀ a b, E a b ≠ 0 ↔ w₁ a b ≠ w₂ a b := fun a b => by rw [hE]; exact sub_ne_zero
  obtain ⟨rw_, hrw⟩ : ∃ rw_ : ι → ℕ, ∀ a, rw_ a = (univ.filter fun b => E a b ≠ 0).card :=
    ⟨_, fun _ => rfl⟩
  have hsumrow : ∑ a, rw_ a = e := by
    rw [he_def, card_filter_prod (fun a b => w₁ a b ≠ w₂ a b)]; apply sum_congr rfl; intro a _; rw [hrw]; simp only [hEne]
  have hsumcol : ∑ b, (univ.filter fun a => E a b ≠ 0).card = e := by
    rw [he_def, card_filter_prod' (fun a b => w₁ a b ≠ w₂ a b)]; apply sum_congr rfl; intro b _; simp only [hEne]
  have hDpos : 0 < D := by linarith
  have he0 : (0 : ℝ) ≤ e := by positivity
  obtain ⟨V1, hV1m⟩ : ∃ V1 : Finset ι, ∀ a, a ∈ V1 ↔ D ≤ 78 * (rw_ a : ℝ) :=
    ⟨univ.filter fun a => D ≤ 78 * (rw_ a : ℝ), fun a => by simp⟩
  have hV1 : (V1.card : ℝ) * D ≤ 78 * e := by
    have h3 : ∑ a ∈ V1, D ≤ ∑ a ∈ V1, 78 * (rw_ a : ℝ) :=
      sum_le_sum fun a ha => (hV1m a).1 ha
    rw [sum_const, nsmul_eq_mul, ← mul_sum] at h3
    have h4 : ∑ a ∈ V1, (rw_ a : ℝ) ≤ e := by
      have : ∑ a ∈ V1, (rw_ a : ℝ) ≤ ∑ a, (rw_ a : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
      have h5 : ∑ a, (rw_ a : ℝ) = e := by exact_mod_cast hsumrow
      linarith
    nlinarith
  obtain ⟨R0, hR0def⟩ : ∃ R0 : Finset κ, R0 = nb nbr V1 := ⟨_, rfl⟩
  have hR0 : R0.card ≤ 13 * V1.card := by
    rw [hR0def]; unfold nb
    refine card_biUnion_le.trans ?_
    calc ∑ a ∈ V1, (univ.image (nbr a)).card ≤ ∑ a ∈ V1, 13 :=
          sum_le_sum fun a _ => card_image_le.trans (by simp)
      _ = 13 * V1.card := by simp [mul_comm]
  have hdist : ∀ z : ι → ZMod 2, H.mulVec z = 0 →
      ((univ.filter fun i => z i ≠ 0).card : ℝ) ≤ D → z = 0 := by
    intro z hz hc
    rcases punct nbr D hexp H hH ∅ ∅ (by simp) (by simp) z (by intro k _; simp [hz]) with h | h
    · funext i; by_contra hi
      have : i ∈ (univ.filter fun i => z i ≠ 0 ∧ i ∉ (∅ : Finset ι)) := by simpa using hi
      rw [h] at this; simp at this
    · simp only [notMem_empty, not_false_eq_true, and_true] at h; linarith
  have prop4 : ∀ k ∉ R0, ∀ b, ∑ a, H k a * E a b = 0 := by
    intro k hk
    obtain ⟨s, hs⟩ : ∃ s : ι → ZMod 2, ∀ b, s b = ∑ a, H k a * E a b := ⟨_, fun _ => rfl⟩
    have hs_eq : s = ∑ a, H k a • w₁ a := by
      funext b
      have hw2 := congrFun (h2 b) k
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hw2
      rw [hs, Finset.sum_apply]
      simp only [hE, mul_sub, sum_sub_distrib, hw2, sub_zero, Pi.smul_apply, smul_eq_mul]
    have hsK : H.mulVec s = 0 := by
      rw [hs_eq, Matrix.mulVec_sum]; simp [Matrix.mulVec_smul, h1]
    obtain ⟨T, hTm⟩ : ∃ T : Finset ι, ∀ a, a ∈ T ↔ H k a ≠ 0 :=
      ⟨univ.filter fun a => H k a ≠ 0, fun a => by simp⟩
    have hcntT : ∀ a ∈ T, 0 < cnt nbr a k := by
      intro a ha
      have ha' := (hTm a).1 ha
      rw [hH] at ha'
      rcases Nat.eq_zero_or_pos (cnt nbr a k) with h0 | h0
      · rw [h0] at ha'; simp at ha'
      · exact h0
    have hT : ∀ a ∈ T, 78 * (rw_ a : ℝ) < D := by
      intro a ha
      obtain ⟨l, hl⟩ := (cnt_pos nbr).1 (hcntT a ha)
      have haV : a ∉ V1 := by
        intro haV; apply hk; rw [hR0def]; exact (mem_nb nbr).2 ⟨a, haV, l, hl⟩
      rw [hV1m] at haV; push_neg at haV; exact haV
    have hTc : T.card ≤ 78 := by
      have h6 : T.card ≤ ∑ a, cnt nbr a k := by
        calc T.card = ∑ a ∈ T, 1 := by simp
          _ ≤ ∑ a ∈ T, cnt nbr a k := sum_le_sum fun a ha => hcntT a ha
          _ ≤ ∑ a, cnt nbr a k := sum_le_sum_of_subset (subset_univ _)
      have h' : ∑ a, cnt nbr a k = (univ.filter fun p : ι × Fin 13 => nbr p.1 p.2 = k).card := by
        rw [card_filter_prod (fun a l => nbr a l = k)]; rfl
      have := hdeg k; omega
    have hsupp : (univ.filter fun b => s b ≠ 0) ⊆
        T.biUnion fun a => univ.filter fun b => E a b ≠ 0 := by
      intro b hb
      simp only [mem_filter, mem_univ, true_and] at hb
      rw [hs] at hb
      obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero hb
      simp only [mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨a, (hTm a).2 (left_ne_zero_of_mul ha), right_ne_zero_of_mul ha⟩
    have hcs : ((univ.filter fun b => s b ≠ 0).card : ℝ) ≤ D := by
      by_cases hTe : T = ∅
      · rw [hTe, biUnion_empty, subset_empty] at hsupp; rw [hsupp]; simp; linarith
      · have hc1 := (card_le_card hsupp).trans card_biUnion_le
        have hlt : ∑ a ∈ T, 78 * (rw_ a : ℝ) < ∑ a ∈ T, D :=
          sum_lt_sum_of_nonempty (nonempty_iff_ne_empty.2 hTe) hT
        rw [sum_const, nsmul_eq_mul, ← mul_sum] at hlt
        have h7 : ((T.card : ℝ)) ≤ 78 := by exact_mod_cast hTc
        have hc1' : ((univ.filter fun b => s b ≠ 0).card : ℝ) ≤ ∑ a ∈ T, (rw_ a : ℝ) := by
          have : (univ.filter fun b => s b ≠ 0).card ≤ ∑ a ∈ T, rw_ a := by
            refine hc1.trans (le_of_eq ?_); apply sum_congr rfl; intro a _; rw [hrw]
          exact_mod_cast this
        nlinarith
    have := hdist s hsK hcs
    intro b; rw [← hs]; exact congrFun this b
  have hR0lt : (R0.card : ℝ) < D / 2 := by
    have h8 : (R0.card : ℝ) ≤ 13 * V1.card := by exact_mod_cast hR0
    have h3 : (R0.card : ℝ) * D < D ^ 2 / 2 := by nlinarith
    by_contra hc; push_neg at hc; nlinarith
  have hR0D : (R0.card : ℝ) + 1 ≤ D := by linarith
  obtain ⟨V, hVc, hVout⟩ := peel nbr D hexp R0 hR0D
  have hVD : (V.card : ℝ) ≤ D := by
    have : (V.card : ℝ) ≤ R0.card := by exact_mod_cast hVc
    linarith
  have hVe : (V.card : ℝ) * D ≤ 1014 * e := by
    have : (V.card : ℝ) ≤ 13 * V1.card := by exact_mod_cast hVc.trans hR0
    nlinarith
  have hcolP : ∀ b, (univ.filter fun a => E a b ≠ 0 ∧ a ∉ V) = ∅ ∨
      D < ((univ.filter fun a => E a b ≠ 0 ∧ a ∉ V).card : ℝ) := by
    intro b
    refine punct nbr D hexp H hH (R0 ∪ nb nbr V) V hVout ?_ (fun a => E a b) ?_
    · intro i hi l; exact mem_union_right _ ((mem_nb nbr).2 ⟨i, hi, l, rfl⟩)
    · intro k hk
      simp only [Matrix.mulVec, dotProduct]
      exact prop4 k (fun h => hk (mem_union_left _ h)) b
  obtain ⟨U, hUm⟩ : ∃ U : Finset ι, ∀ b, b ∈ U ↔ ∃ a, a ∉ V ∧ E a b ≠ 0 :=
    ⟨univ.filter fun b => ∃ a, a ∉ V ∧ E a b ≠ 0, fun b => by simp⟩
  have hUe : (U.card : ℝ) * D ≤ e := by
    have h9 : ∀ b ∈ U, D ≤ ((univ.filter fun a => E a b ≠ 0).card : ℝ) := by
      intro b hb
      obtain ⟨a, haV, hne⟩ := (hUm b).1 hb
      rcases hcolP b with h | h
      · have : a ∈ (univ.filter fun a => E a b ≠ 0 ∧ a ∉ V) := by simp [haV, hne]
        rw [h] at this; simp at this
      · have : (univ.filter fun a => E a b ≠ 0 ∧ a ∉ V).card ≤
            (univ.filter fun a => E a b ≠ 0).card := by
          apply card_le_card; intro a; simp only [mem_filter, mem_univ, true_and]; tauto
        have : ((univ.filter fun a => E a b ≠ 0 ∧ a ∉ V).card : ℝ) ≤
            ((univ.filter fun a => E a b ≠ 0).card : ℝ) := by exact_mod_cast this
        linarith
    have h3 : ∑ b ∈ U, D ≤ ∑ b ∈ U, ((univ.filter fun a => E a b ≠ 0).card : ℝ) :=
      sum_le_sum h9
    rw [sum_const, nsmul_eq_mul] at h3
    have h4 : ∑ b ∈ U, ((univ.filter fun a => E a b ≠ 0).card : ℝ) ≤ e := by
      have : ∑ b ∈ U, ((univ.filter fun a => E a b ≠ 0).card : ℝ) ≤
          ∑ b, ((univ.filter fun a => E a b ≠ 0).card : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
      have h5 : ∑ b, ((univ.filter fun a => E a b ≠ 0).card : ℝ) = e := by
        exact_mod_cast hsumcol
      linarith
    linarith
  have hUD : (U.card : ℝ) ≤ D := by
    by_contra hc; push_neg at hc; nlinarith
  have memK : ∀ z, z ∈ LinearMap.ker H.mulVecLin ↔ H.mulVec z = 0 := fun z => by
    simp [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  let resV : (ι → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) :=
    { toFun := fun y a => if a ∈ V then 0 else y a
      map_add' := by intro x y; funext a; by_cases h : a ∈ V <;> simp [h]
      map_smul' := by intro c x; funext a; by_cases h : a ∈ V <;> simp [h] }
  let f := resV ∘ₗ (LinearMap.ker H.mulVecLin).subtype
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    apply Subtype.ext
    show (c : ι → ZMod 2) = 0
    apply hdist c ((memK c).1 c.2)
    have hsub : (univ.filter fun i => (c : ι → ZMod 2) i ≠ 0) ⊆ V := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      by_contra hiV
      have := congrFun hc i
      simp [f, resV, hiV] at this
      exact hi this
    exact le_trans (by exact_mod_cast card_le_card hsub) hVD
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective f hf
  obtain ⟨M0, hM0⟩ : ∃ M0 : ι → ι → ZMod 2, ∀ a, M0 a = if a ∈ V then 0 else w₁ a :=
    ⟨fun a => if a ∈ V then 0 else w₁ a, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ι → ι → ZMod 2, ∀ a b, N a b = (ψ (fun a' => M0 a' b) : ι → ZMod 2) a :=
    ⟨fun a b => (ψ (fun a' => M0 a' b) : ι → ZMod 2) a, fun _ _ => rfl⟩
  have hcolK : ∀ b, H.mulVec (fun a => N a b) = 0 := by
    intro b
    have : (fun a => N a b) = (ψ (fun a' => M0 a' b) : ι → ZMod 2) := by funext a; rw [hN]
    rw [this]; exact (memK _).1 (ψ _).2
  have hM0K : ∀ a', H.mulVec (M0 a') = 0 := by
    intro a'; rw [hM0]; by_cases h : a' ∈ V
    · simp [h]
    · simp [h, h1]
  have hrowK : ∀ a, H.mulVec (N a) = 0 := by
    intro a
    let φa : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      (LinearMap.proj a) ∘ₗ (LinearMap.ker H.mulVecLin).subtype ∘ₗ ψ
    have hNa : N a = ∑ a', φa (fun j => if a' = j then 1 else 0) • M0 a' := by
      funext b
      have hp : (fun a' => M0 a' b) =
          ∑ a', M0 a' b • (fun j => if a' = j then (1 : ZMod 2) else 0) := pi_eq_sum_univ _
      have : N a b = φa (fun a' => M0 a' b) := by rw [hN]; rfl
      rw [this, hp, map_sum]
      simp only [map_smul, smul_eq_mul, Finset.sum_apply, Pi.smul_apply]
      apply sum_congr rfl; intro a' _; ring
    rw [hNa, Matrix.mulVec_sum]
    simp [Matrix.mulVec_smul, hM0K]
  have hcolU : ∀ b ∉ U, (fun a => N a b) = (fun a => w₂ a b) := by
    intro b hb
    have hcol : (fun a' => M0 a' b) = f ⟨fun a => w₂ a b, (memK _).2 (h2 b)⟩ := by
      funext a
      show M0 a b = (if a ∈ V then 0 else w₂ a b)
      rw [hM0]
      by_cases ha : a ∈ V
      · simp [ha]
      · simp only [ha, if_false]
        have hE0 : ¬ E a b ≠ 0 := fun hne => hb ((hUm b).2 ⟨a, ha, hne⟩)
        push_neg at hE0; rw [hE] at hE0; exact sub_eq_zero.1 hE0
    funext a
    rw [hN, hcol]
    have := LinearMap.congr_fun hψ ⟨fun a => w₂ a b, (memK _).2 (h2 b)⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [this]
  have hrowV : ∀ a ∉ V, N a = w₁ a := by
    intro a ha
    have hd : H.mulVec (N a - w₁ a) = 0 := by rw [Matrix.mulVec_sub, hrowK, h1, sub_zero]
    have hsupp : (univ.filter fun b => (N a - w₁ a) b ≠ 0) ⊆ U := by
      intro b hb
      simp only [mem_filter, mem_univ, true_and, Pi.sub_apply] at hb
      by_contra hbU
      have h10 := congrFun (hcolU b hbU) a
      have hE0 : ¬ E a b ≠ 0 := fun hne => hbU ((hUm b).2 ⟨a, ha, hne⟩)
      push_neg at hE0; rw [hE] at hE0
      exact hb (by rw [h10, sub_eq_zero.1 hE0, sub_self])
    have := hdist _ hd (le_trans (by exact_mod_cast card_le_card hsupp) hUD)
    exact sub_eq_zero.1 this
  refine ⟨N, hrowK, hcolK, ?_⟩
  have hr : (univ.filter fun a => w₁ a ≠ N a) ⊆ V := by
    intro a ha; simp only [mem_filter, mem_univ, true_and] at ha
    by_contra hv; exact ha (hrowV a hv).symm
  have hc : (univ.filter fun b => (fun a => w₂ a b) ≠ (fun a => N a b)) ⊆ U := by
    intro b hb; simp only [mem_filter, mem_univ, true_and] at hb
    by_contra hu; exact hb (hcolU b hu).symm
  have hr' : ((univ.filter fun a => w₁ a ≠ N a).card : ℝ) ≤ V.card := by
    exact_mod_cast card_le_card hr
  have hc' : ((univ.filter fun b => (fun a => w₂ a b) ≠ (fun a => N a b)).card : ℝ) ≤ U.card := by
    exact_mod_cast card_le_card hc
  nlinarith
end
end L15B2
open L15B2 Finset in
theorem solution (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (r : ℕ)
    (nbr : Fin (6 * r) → Fin 13 → Fin r)
    (hdeg : ∀ j : Fin r,
      (Finset.univ.filter fun p : Fin (6 * r) × Fin 13 => nbr p.1 p.2 = j).card ≤ 78)
    (hexp : ∀ S : Finset (Fin (6 * r)), (S.card : ℝ) ≤ δ * (6 * r : ℕ) →
      11 * S.card ≤ (S.biUnion fun i => Finset.univ.image (nbr i)).card) :
    (∀ z : Fin (6 * r) → ZMod 2,
        (Matrix.of fun (k : Fin r) (i : Fin (6 * r)) =>
          (((Finset.univ.filter fun l : Fin 13 => nbr i l = k).card : ℕ) : ZMod 2)).mulVec z = 0 →
        z ≠ 0 → δ * (6 * r : ℕ) ≤ ((Finset.univ.filter fun i => z i ≠ 0).card : ℝ)) ∧
    ∀ w₁ w₂ : Fin (6 * r) → Fin (6 * r) → ZMod 2,
      (∀ a, (Matrix.of fun (k : Fin r) (i : Fin (6 * r)) =>
          (((Finset.univ.filter fun l : Fin 13 => nbr i l = k).card : ℕ) : ZMod 2)).mulVec (w₁ a) = 0) →
      (∀ b, (Matrix.of fun (k : Fin r) (i : Fin (6 * r)) =>
          (((Finset.univ.filter fun l : Fin 13 => nbr i l = k).card : ℕ) : ZMod 2)).mulVec
            (fun a => w₂ a b) = 0) →
      ∃ w : Fin (6 * r) → Fin (6 * r) → ZMod 2,
        (∀ a, (Matrix.of fun (k : Fin r) (i : Fin (6 * r)) =>
          (((Finset.univ.filter fun l : Fin 13 => nbr i l = k).card : ℕ) : ZMod 2)).mulVec (w a) = 0) ∧
        (∀ b, (Matrix.of fun (k : Fin r) (i : Fin (6 * r)) =>
          (((Finset.univ.filter fun l : Fin 13 => nbr i l = k).card : ℕ) : ZMod 2)).mulVec
            (fun a => w a b) = 0) ∧
        δ ^ 2 / 5000 * (6 * r : ℕ) *
            (((Finset.univ.filter fun a => w₁ a ≠ w a).card : ℝ) +
              ((Finset.univ.filter fun b => (fun a => w₂ a b) ≠ (fun a => w a b)).card : ℝ)) ≤
          ((Finset.univ.filter fun p : Fin (6 * r) × Fin (6 * r) =>
            w₁ p.1 p.2 ≠ w₂ p.1 p.2).card : ℝ) := by
  set H := Matrix.of fun (k : Fin r) (i : Fin (6 * r)) =>
          (((Finset.univ.filter fun l : Fin 13 => nbr i l = k).card : ℕ) : ZMod 2) with hHdef
  have hH : ∀ k i, H k i = (L15B2.cnt nbr i k : ZMod 2) := fun k i => rfl
  have hdeg' : ∀ k : Fin r, (univ.filter fun p : Fin (6 * r) × Fin 13 => nbr p.1 p.2 = k).card ≤ 78 :=
    hdeg
  set D : ℝ := δ * ((6 * r : ℕ) : ℝ) with hD
  have hDnn : 0 ≤ D := by positivity
  refine ⟨?_, ?_⟩
  · intro z hz hz0
    have hA : ∀ u ∉ (∅ : Finset (Fin (6 * r))), (univ.filter fun l => nbr u l ∈ (∅ : Finset (Fin r))).card ≤ 4 := by
      intro u _; simp
    have hB : ∀ i ∈ (∅ : Finset (Fin (6 * r))), ∀ l, nbr i l ∈ (∅ : Finset (Fin r)) := by
      intro i hi; simp at hi
    have hC : ∀ k ∉ (∅ : Finset (Fin r)), H.mulVec z k = 0 := by
      intro k _; rw [hz]; rfl
    rcases L15B2.punct nbr D hexp H hH ∅ ∅ hA hB z hC with h | h
    · exfalso; apply hz0; funext i; by_contra hi
      have : i ∈ (univ.filter fun i => z i ≠ 0 ∧ i ∉ (∅ : Finset (Fin (6 * r)))) := by simpa using hi
      rw [h] at this; simp at this
    · simp only [notMem_empty, not_false_eq_true, and_true] at h; linarith
  · intro w₁ w₂ h1 h2
    set e : ℕ := (univ.filter fun p : Fin (6 * r) × Fin (6 * r) => w₁ p.1 p.2 ≠ w₂ p.1 p.2).card with he
    have hcardn : ∀ (s : Finset (Fin (6 * r))), (s.card : ℝ) ≤ ((6 * r : ℕ) : ℝ) := fun s => by
      have := card_le_univ s; rw [Fintype.card_fin] at this; exact_mod_cast this
    by_cases he0 : e = 0
    · have h0 : (univ.filter fun p : Fin (6 * r) × Fin (6 * r) => w₁ p.1 p.2 ≠ w₂ p.1 p.2) = ∅ := by
        rw [← card_eq_zero]; exact he0
      refine ⟨w₁, h1, ?_, ?_⟩
      · intro b
        have : (fun a => w₁ a b) = fun a => w₂ a b := by
          funext a; by_contra hne
          have : (a, b) ∈ (univ.filter fun p : Fin (6 * r) × Fin (6 * r) => w₁ p.1 p.2 ≠ w₂ p.1 p.2) := by
            simp only [mem_filter, mem_univ, true_and]; exact hne
          rw [h0] at this; simp at this
        rw [this]; exact h2 b
      · 
        have hc : (univ.filter fun b => (fun a => w₂ a b) ≠ (fun a => w₁ a b)) = ∅ := by
          rw [filter_eq_empty_iff]; intro b _ hne; apply hne; funext a; by_contra hab
          have : (a, b) ∈ (univ.filter fun p : Fin (6 * r) × Fin (6 * r) => w₁ p.1 p.2 ≠ w₂ p.1 p.2) := by
            simp only [mem_filter, mem_univ, true_and]; exact fun h => hab h.symm
          rw [h0] at this; simp at this
        rw [hc]; simp
    · have he1 : (1 : ℝ) ≤ e := by exact_mod_cast Nat.one_le_iff_ne_zero.2 he0
      by_cases hbig : D < 2 ∨ D ^ 2 ≤ 2028 * (e : ℝ)
      · refine ⟨0, fun a => by simp, fun b => by exact Matrix.mulVec_zero H, ?_⟩
        have hr := hcardn (univ.filter fun a => w₁ a ≠ (0 : Fin (6 * r) → Fin (6 * r) → ZMod 2) a)
        have hc := hcardn (univ.filter fun b => (fun a => w₂ a b) ≠
          (fun a => (0 : Fin (6 * r) → Fin (6 * r) → ZMod 2) a b))
        have hn0 : (0 : ℝ) ≤ ((6 * r : ℕ) : ℝ) := by positivity
        have key : δ ^ 2 / 5000 * ((6 * r : ℕ) : ℝ) * (((6 * r : ℕ) : ℝ) + ((6 * r : ℕ) : ℝ)) ≤ e := by
          have hid : δ ^ 2 / 5000 * ((6 * r : ℕ) : ℝ) * (((6 * r : ℕ) : ℝ) + ((6 * r : ℕ) : ℝ)) = D ^ 2 / 2500 := by
            rw [hD]; ring
          rw [hid]
          rcases hbig with hb | hb
          · have : D ^ 2 < 4 := by nlinarith
            linarith
          · linarith
        have hm := mul_le_mul_of_nonneg_left (add_le_add hr hc)
          (show (0:ℝ) ≤ δ ^ 2 / 5000 * ((6 * r : ℕ) : ℝ) by positivity)
        linarith
      · push_neg at hbig
        obtain ⟨w, hw1, hw2, hw3⟩ := L15B2.agree_main nbr D hbig.1 hexp hdeg' H hH w₁ w₂ h1 h2
          (by rw [← he]; linarith)
        refine ⟨w, hw1, hw2, ?_⟩
        rw [← he] at hw3
        set X := ((univ.filter fun a => w₁ a ≠ w a).card : ℝ) +
          ((univ.filter fun b => (fun a => w₂ a b) ≠ (fun a => w a b)).card : ℝ)
        have hX : 0 ≤ X := by positivity
        have he0' : (0 : ℝ) ≤ e := by positivity
        have : δ ^ 2 / 5000 * ((6 * r : ℕ) : ℝ) * X = δ / 5000 * (X * D) := by rw [hD]; ring
        rw [this]
        have : δ / 5000 * (X * D) ≤ δ / 5000 * (1015 * e) :=
          mul_le_mul_of_nonneg_left hw3 (by positivity)
        nlinarith

-- Prove2me | solution 1 for FairShareAlmostAll.Slack.realize_configurations
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:56:20.239049+00:00
-- url     : https://prove2.me/submissions/7fe8d5e3-d37a-4351-bba8-e906e186b5c6

import Mathlib
import Theorems.hex_72.hex_b4.Thm_FairShareAlmostAll_Slack_faithful_rounding
import Theorems.hex_aa.hex_ab.Thm_FairShareAlmostAll_Slack_bucket_supply
import Theorems.hex_4f.hex_c3.Thm_FairShareAlmostAll_Slack_enough_buffers

open FairShareAlmostAll.Slack AnyPriceShare.Bidding

namespace FSAA_REAL

lemma prefixSize_mono (q : ℕ) : Monotone (prefixSize q) := by
  intro a b hab
  unfold prefixSize
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hab)
    (fun _ _ _ => Nat.zero_le _)

lemma mem_bucket (q m h : ℕ) (g : Fin m) :
    g ∈ bucket q m h ↔ prefixSize q (h - 1) ≤ g.val ∧ g.val < prefixSize q h := by
  unfold bucket; simp

lemma bucket_lt {q m j j' : ℕ} (hjj : j < j') {g g' : Fin m}
    (hg : g ∈ bucket q m j) (hg' : g' ∈ bucket q m j') : g < g' := by
  rw [mem_bucket] at hg hg'
  have : prefixSize q j ≤ prefixSize q (j' - 1) := prefixSize_mono q (by omega)
  show g.val < g'.val
  omega

lemma bucket_eq_of_mem {q m j j' : ℕ} {g : Fin m}
    (hg : g ∈ bucket q m j) (hg' : g ∈ bucket q m j') : j = j' := by
  rcases lt_trichotomy j j' with h | h | h
  · exact absurd (bucket_lt h hg hg') (lt_irrefl _)
  · exact h
  · exact absurd (bucket_lt h hg' hg) (lt_irrefl _)

lemma bucket_disjoint {q m j j' : ℕ} (h : j ≠ j') : Disjoint (bucket q m j) (bucket q m j') := by
  rw [Finset.disjoint_left]
  intro g hg hg'
  exact h (bucket_eq_of_mem hg hg')

lemma buffer_sub (q m h : ℕ) : buffer q m h ⊆ bucket q m h \ reserve q m := by
  intro g hg
  unfold buffer at hg
  simp only [Finset.mem_filter] at hg
  exact hg.1

lemma buffer_sub_bucket (q m h : ℕ) : buffer q m h ⊆ bucket q m h :=
  fun g hg => (Finset.mem_sdiff.mp (buffer_sub q m h hg)).1

lemma buffer_not_reserve (q m h : ℕ) {g : Fin m} (hg : g ∈ buffer q m h) : g ∉ reserve q m :=
  (Finset.mem_sdiff.mp (buffer_sub q m h hg)).2

lemma buffer_sub_all (q m h : ℕ) (hh : h ∈ Finset.Icc 1 (bucketCount q m)) :
    buffer q m h ⊆ allBuffers q m := by
  intro g hg
  unfold allBuffers
  exact Finset.mem_biUnion.mpr ⟨h, hh, hg⟩

lemma mem_ordinary (q m : ℕ) (g : Fin m) :
    g ∈ ordinary q m ↔ g ∉ reserve q m ∧ g ∉ allBuffers q m := by
  unfold ordinary; simp

lemma ordinaryBucket_sub (q m h : ℕ) : ordinaryBucket q m h ⊆ bucket q m h := by
  intro g hg; unfold ordinaryBucket at hg; exact (Finset.mem_inter.mp hg).2

lemma ordinaryBucket_sub_ord (q m h : ℕ) : ordinaryBucket q m h ⊆ ordinary q m := by
  intro g hg; unfold ordinaryBucket at hg; exact (Finset.mem_inter.mp hg).1

/-- buffers of a bucket precede its ordinary goods -/
lemma buffer_lt_ordinary (q m h : ℕ) (hh : h ∈ Finset.Icc 1 (bucketCount q m)) {e g : Fin m}
    (he : e ∈ buffer q m h) (hg : g ∈ ordinaryBucket q m h) : e < g := by
  classical
  have hgb : g ∈ bucket q m h := ordinaryBucket_sub q m h hg
  have hgo := (mem_ordinary q m g).mp (ordinaryBucket_sub_ord q m h hg)
  have hgnb : g ∉ buffer q m h := fun hh' => hgo.2 (buffer_sub_all q m h hh hh')
  have he' := he
  have hgnb0 := hgnb
  unfold buffer at he' hgnb
  simp only [Finset.mem_filter, not_and, not_lt] at he' hgnb
  have hgav : g ∈ bucket q m h \ reserve q m := Finset.mem_sdiff.mpr ⟨hgb, hgo.1⟩
  have h1 := hgnb hgav
  rcases lt_trichotomy e g with hlt | heq | hgt
  · exact hlt
  · exact absurd (heq ▸ he) hgnb0
  · exfalso
    have hsub : ((bucket q m h \ reserve q m).filter (fun r => r < g)) ⊆
        ((bucket q m h \ reserve q m).filter (fun r => r < e)) := by
      intro r hr
      simp only [Finset.mem_filter] at hr ⊢
      exact ⟨hr.1, lt_trans hr.2 hgt⟩
    have := Finset.card_le_card hsub
    omega

lemma inj_exists {α β : Type} [DecidableEq α] (s : Finset α) (t : Finset β) (d : α → β)
    (h : s.card ≤ t.card) : ∃ f : α → β, (∀ a ∈ s, f a ∈ t) ∧ Set.InjOn f s := by
  classical
  have hne : Nonempty (s ↪ t) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  obtain ⟨e⟩ := hne
  refine ⟨fun a => if ha : a ∈ s then (e ⟨a, ha⟩).1 else d a, ?_, ?_⟩
  · intro a ha; simp only [ha, dite_true]; exact (e ⟨a, ha⟩).2
  · intro a ha b hb hab
    simp only [Finset.mem_coe] at ha hb
    simp only [ha, hb, dite_true] at hab
    have := e.injective (Subtype.ext hab)
    simpa using this

lemma cutoff_bounds {n m : ℕ} (X : Instance n m) (q : ℕ) (i : Fin n) (hH : 1 ≤ bucketCount q m) :
    1 ≤ cutoff X q i ∧ cutoff X q i ≤ bucketCount q m := by
  have hmem : bucketCount q m ∈ {h : ℕ | 1 ≤ h ∧ h ≤ bucketCount q m ∧
      (h = bucketCount q m ∨ (bucket q m h).card ≥ (q : ℝ) / X.entitlement i)} :=
    ⟨hH, le_rfl, Or.inl rfl⟩
  have := Nat.sInf_mem ⟨_, hmem⟩
  exact ⟨this.1, this.2.1⟩

lemma target_pos {n m : ℕ} (X : Instance n m) (i : Fin n) (hi : i ∈ active X) : 0 < target X i := by
  unfold active at hi; simpa using hi

lemma capped_nonneg {n m : ℕ} (X : Instance n m) (i : Fin n) (hi : i ∈ active X) (g : Fin m) :
    0 ≤ capped X i g := by
  unfold capped
  exact le_min (div_nonneg (X.value_nonneg i g) (target_pos X i hi).le) zero_le_one

lemma capped_anti {n m : ℕ} (X : Instance n m) (i : Fin n) (hi : i ∈ active X)
    (hanti : Antitone (X.value i)) {g g' : Fin m} (hle : g ≤ g') : capped X i g' ≤ capped X i g := by
  unfold capped
  exact min_le_min_right _ (div_le_div_of_nonneg_right (hanti hle) (target_pos X i hi).le)

lemma sum_over_buckets {m : ℕ} (q : ℕ) (P : Finset (Fin m)) (s : Finset ℕ) (f : Fin m → ℝ) :
    ∑ g ∈ P ∩ s.biUnion (bucket q m), f g = ∑ j ∈ s, ∑ g ∈ P ∩ bucket q m j, f g := by
  classical
  rw [Finset.inter_biUnion, Finset.sum_biUnion]
  intro a _ b _ hab
  exact Finset.disjoint_of_subset_left Finset.inter_subset_right
    (Finset.disjoint_of_subset_right Finset.inter_subset_right (bucket_disjoint hab))

lemma tailFraction_nonneg {n m : ℕ} (X : Instance n m) (q : ℕ) (i : Fin n) (hi : i ∈ active X)
    (P : Finset (Fin m)) : 0 ≤ tailFraction X q i P := by
  unfold tailFraction
  split_ifs with h
  · apply div_nonneg _ h.le
    unfold cappedValue addVal
    exact Finset.sum_nonneg (fun g _ => capped_nonneg X i hi g)
  · exact le_rfl

lemma tailFraction_mul {n m : ℕ} (X : Instance n m) (q : ℕ) (i : Fin n) (hi : i ∈ active X)
    (P : Finset (Fin m)) :
    tailFraction X q i P * cappedValue X i (tail X q i) = cappedValue X i (P ∩ tail X q i) := by
  unfold tailFraction
  split_ifs with h
  · exact div_mul_cancel₀ _ h.ne'
  · have h0 : 0 ≤ cappedValue X i (tail X q i) := by
      unfold cappedValue addVal
      exact Finset.sum_nonneg (fun g _ => capped_nonneg X i hi g)
    have he : cappedValue X i (tail X q i) = 0 := le_antisymm (not_lt.mp h) h0
    have h1 : cappedValue X i (P ∩ tail X q i) ≤ cappedValue X i (tail X q i) := by
      unfold cappedValue addVal
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun g _ _ => capped_nonneg X i hi g)
    have h2 : 0 ≤ cappedValue X i (P ∩ tail X q i) := by
      unfold cappedValue addVal
      exact Finset.sum_nonneg (fun g _ => capped_nonneg X i hi g)
    rw [he] at h1
    linarith

/-- Claim T: the fractional tail share from `U` dominates `λ` times the value of the next bucket. -/
lemma tail_share {m : ℕ} (U C : Finset (Fin m)) (f : Fin m → ℝ)
    (hord : ∀ g ∈ U, ∀ g' ∈ C, f g' ≤ f g) (lam : ℝ) (hlam : 0 ≤ lam)
    (h0 : U.card = 0 → lam = 0) :
    lam * ∑ g ∈ C, f g ≤ ((C.card : ℝ) * lam / U.card) * ∑ g ∈ U, f g := by
  rcases Nat.eq_zero_or_pos U.card with hU | hU
  · rw [h0 hU]; simp
  · have hUr : (0 : ℝ) < U.card := by exact_mod_cast hU
    have key : (U.card : ℝ) * ∑ g ∈ C, f g ≤ (C.card : ℝ) * ∑ g ∈ U, f g := by
      rw [Finset.mul_sum]
      have : ∀ g' ∈ C, (U.card : ℝ) * f g' ≤ ∑ g ∈ U, f g := by
        intro g' hg'
        have := Finset.sum_le_sum (fun g hg => hord g hg g' hg')
        simpa [Finset.sum_const, nsmul_eq_mul] using this
      calc ∑ g' ∈ C, (U.card : ℝ) * f g' ≤ ∑ g' ∈ C, ∑ g ∈ U, f g := Finset.sum_le_sum this
        _ = (C.card : ℝ) * ∑ g ∈ U, f g := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [div_mul_eq_mul_div, le_div_iff₀ hUr]
    nlinarith [mul_le_mul_of_nonneg_left key hlam]

lemma sum_biUnion_buckets {m : ℕ} (q : ℕ) (s : Finset ℕ) (f : Fin m → ℝ) :
    ∑ g ∈ s.biUnion (bucket q m), f g = ∑ j ∈ s, ∑ g ∈ bucket q m j, f g := by
  classical
  rw [Finset.sum_biUnion]
  intro a _ b _ hab
  exact bucket_disjoint hab

noncomputable def Req {n m : ℕ} (X : Instance n m) (q : ℕ) (I : Finset (Fin n))
    (P : Fin n → Finset (Fin m)) (j : ℕ) : Finset (Σ _ : Fin n, Fin m) := by
  classical
  exact (I.filter (fun i => j ≤ cutoff X q i)).sigma (fun i => P i ∩ bucket q m j)

lemma mem_Req {n m : ℕ} (X : Instance n m) (q : ℕ) (I : Finset (Fin n))
    (P : Fin n → Finset (Fin m)) (j : ℕ) (p : Σ _ : Fin n, Fin m) :
    p ∈ Req X q I P j ↔ p.1 ∈ I ∧ j ≤ cutoff X q p.1 ∧ p.2 ∈ P p.1 ∧ p.2 ∈ bucket q m j := by
  classical
  unfold Req
  rcases p with ⟨a, b⟩
  simp [Finset.mem_sigma, and_assoc]

lemma request_sum_split {n m : ℕ} (X : Instance n m) (q j : ℕ) (I : Finset (Fin n))
    (P : Fin n → Finset (Fin m)) :
    ∑ i ∈ I, request X q j i (P i) = ((Req X q I P j).card : ℝ) +
      ((bucket q m j).card : ℝ) *
        ∑ i ∈ I.filter (fun i => cutoff X q i < j), tailFraction X q i (P i) := by
  classical
  have hc : ((Req X q I P j).card : ℝ) =
      ∑ i ∈ I.filter (fun i => j ≤ cutoff X q i), ((P i ∩ bucket q m j).card : ℝ) := by
    unfold Req
    rw [Finset.card_sigma]; push_cast; rfl
  rw [hc, Finset.mul_sum]
  unfold request
  rw [Finset.sum_ite]
  congr 1
  apply Finset.sum_congr
  · ext i; simp [not_le]
  · intro i _; rfl

noncomputable def Hd {n m : ℕ} (X : Instance n m) (q : ℕ) (I : Finset (Fin n))
    (P : Fin n → Finset (Fin m)) (F : ℕ → (Σ _ : Fin n, Fin m) → Fin m) : Finset (Fin m) := by
  classical
  exact (Finset.Icc 2 (bucketCount q m)).biUnion (fun j => (Req X q I P j).image (F j))

noncomputable def head {n m : ℕ} (X : Instance n m) (q : ℕ) (I : Finset (Fin n))
    (P : Fin n → Finset (Fin m)) (F : ℕ → (Σ _ : Fin n, Fin m) → Fin m) (i : Fin n) :
    Finset (Fin m) := by
  classical
  exact (Finset.Icc 2 (bucketCount q m)).biUnion
    (fun j => ((Req X q I P j).filter (fun p => p.1 = i)).image (F j))

noncomputable def Uset {n m : ℕ} (X : Instance n m) (q : ℕ) (I : Finset (Fin n))
    (P : Fin n → Finset (Fin m)) (F : ℕ → (Σ _ : Fin n, Fin m) → Fin m) (j : ℕ) :
    Finset (Fin m) := by
  classical
  exact ordinaryBucket q m (j - 1) \ Hd X q I P F

noncomputable def yfrac {n m : ℕ} (X : Instance n m) (q : ℕ) (I : Finset (Fin n))
    (P : Fin n → Finset (Fin m)) (F : ℕ → (Σ _ : Fin n, Fin m) → Fin m) (i : Fin n)
    (g : Fin m) : ℝ := by
  classical
  exact ∑ j ∈ Finset.Icc 2 (bucketCount q m),
    if i ∈ I ∧ cutoff X q i < j ∧ g ∈ Uset X q I P F j then
      ((bucket q m j).card : ℝ) * tailFraction X q i (P i) / ((Uset X q I P F j).card : ℝ)
    else 0

/-- Good properties of a head-injection family `F`. -/
def GoodF {n m : ℕ} (X : Instance n m) (q : ℕ) (I : Finset (Fin n))
    (P : Fin n → Finset (Fin m)) (F : ℕ → (Σ _ : Fin n, Fin m) → Fin m) : Prop :=
  ∀ j ∈ Finset.Icc 2 (bucketCount q m),
    (∀ p ∈ Req X q I P j, F j p ∈ ordinaryBucket q m (j - 1)) ∧ Set.InjOn (F j) (Req X q I P j)

section
variable {n m : ℕ} (X : Instance n m) (q : ℕ) (I : Finset (Fin n))
    (P : Fin n → Finset (Fin m)) (F : ℕ → (Σ _ : Fin n, Fin m) → Fin m)

lemma mem_Hd {g : Fin m} : g ∈ Hd X q I P F ↔
    ∃ j ∈ Finset.Icc 2 (bucketCount q m), ∃ p ∈ Req X q I P j, F j p = g := by
  classical
  unfold Hd; simp

lemma mem_head {i : Fin n} {g : Fin m} : g ∈ head X q I P F i ↔
    ∃ j ∈ Finset.Icc 2 (bucketCount q m), ∃ p ∈ Req X q I P j, p.1 = i ∧ F j p = g := by
  classical
  unfold head; simp [and_assoc]

lemma ordB_idx {j j' : ℕ} (hj : j ∈ Finset.Icc 2 (bucketCount q m))
    (hj' : j' ∈ Finset.Icc 2 (bucketCount q m)) {g : Fin m}
    (hg : g ∈ ordinaryBucket q m (j - 1)) (hg' : g ∈ ordinaryBucket q m (j' - 1)) : j = j' := by
  have := bucket_eq_of_mem (ordinaryBucket_sub q m _ hg) (ordinaryBucket_sub q m _ hg')
  simp only [Finset.mem_Icc] at hj hj'
  omega

lemma Hd_inter (hF : GoodF X q I P F) {j : ℕ} (hj : j ∈ Finset.Icc 2 (bucketCount q m)) :
    ordinaryBucket q m (j - 1) ∩ Hd X q I P F = (Req X q I P j).image (F j) := by
  classical
  ext g
  simp only [Finset.mem_inter, Finset.mem_image, mem_Hd]
  constructor
  · rintro ⟨hg, j', hj', p, hp, rfl⟩
    have := ordB_idx q hj hj' hg ((hF j' hj').1 p hp)
    subst this
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(hF j hj).1 p hp, j, hj, p, hp, rfl⟩

lemma card_U (hF : GoodF X q I P F) {j : ℕ} (hj : j ∈ Finset.Icc 2 (bucketCount q m)) :
    (Uset X q I P F j).card + (Req X q I P j).card = (ordinaryBucket q m (j - 1)).card := by
  classical
  have h1 := Finset.card_sdiff_add_card_inter (ordinaryBucket q m (j - 1)) (Hd X q I P F)
  rw [Hd_inter X q I P F hF hj, Finset.card_image_of_injOn (hF j hj).2] at h1
  unfold Uset
  convert h1

lemma U_sub {j : ℕ} : Uset X q I P F j ⊆ ordinaryBucket q m (j - 1) := by
  classical
  unfold Uset; exact Finset.sdiff_subset

lemma U_disj_Hd {j : ℕ} : Disjoint (Uset X q I P F j) (Hd X q I P F) := by
  classical
  unfold Uset; exact Finset.sdiff_disjoint

lemma head_sub_Hd (i : Fin n) : head X q I P F i ⊆ Hd X q I P F := by
  intro g hg
  rw [mem_head] at hg
  rw [mem_Hd]
  obtain ⟨j, hj, p, hp, _, hpg⟩ := hg
  exact ⟨j, hj, p, hp, hpg⟩

lemma head_disj (hF : GoodF X q I P F) {i k : Fin n} (hik : i ≠ k) :
    Disjoint (head X q I P F i) (head X q I P F k) := by
  rw [Finset.disjoint_left]
  intro g hgi hgk
  rw [mem_head] at hgi hgk
  obtain ⟨j, hj, p, hp, hpi, rfl⟩ := hgi
  obtain ⟨j', hj', p', hp', hpk, hpg⟩ := hgk
  have h2 := (hF j' hj').1 p' hp'
  rw [hpg] at h2
  have := ordB_idx q hj hj' ((hF j hj).1 p hp) h2
  subst this
  have := (hF j hj).2 hp' hp hpg
  apply hik
  rw [← hpi, ← hpk, this]

/-- Elements of a supply set `S_{j-1}` with `2 ≤ j ≤ H` are ordinary and lie outside bucket `H`. -/
lemma low_ord {j : ℕ} (hj : j ∈ Finset.Icc 2 (bucketCount q m)) {g : Fin m}
    (hg : g ∈ ordinaryBucket q m (j - 1)) :
    g ∈ ordinary q m ∧ g ∉ bucket q m (bucketCount q m) := by
  refine ⟨ordinaryBucket_sub_ord q m _ hg, fun hH => ?_⟩
  have := bucket_eq_of_mem (ordinaryBucket_sub q m _ hg) hH
  simp only [Finset.mem_Icc] at hj
  omega

lemma Hd_low (hF : GoodF X q I P F) {g : Fin m} (hg : g ∈ Hd X q I P F) :
    g ∈ ordinary q m ∧ g ∉ bucket q m (bucketCount q m) := by
  rw [mem_Hd] at hg
  obtain ⟨j, hj, p, hp, rfl⟩ := hg
  exact low_ord q hj ((hF j hj).1 p hp)

end

section
variable {n m : ℕ} (X : Instance n m) (q : ℕ) (I : Finset (Fin n))
    (P : Fin n → Finset (Fin m)) (F : ℕ → (Σ _ : Fin n, Fin m) → Fin m)

lemma req_filter_sum (i : Fin n) (hi : i ∈ I) (j : ℕ) (f : Fin m → ℝ) :
    ∑ p ∈ (Req X q I P j).filter (fun p => p.1 = i), f p.2 =
      if j ≤ cutoff X q i then ∑ g ∈ P i ∩ bucket q m j, f g else 0 := by
  classical
  rw [Finset.sum_filter]
  unfold Req
  rw [Finset.sum_sigma]
  by_cases hji : j ≤ cutoff X q i
  · rw [if_pos hji]
    have his : i ∈ I.filter (fun i => j ≤ cutoff X q i) := Finset.mem_filter.mpr ⟨hi, hji⟩
    rw [Finset.sum_eq_single_of_mem i his]
    · simp
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro g _
      simp [hb]
  · rw [if_neg hji]
    apply Finset.sum_eq_zero
    intro a ha
    have hai : a ≠ i := by
      rintro rfl
      exact hji (Finset.mem_filter.mp ha).2
    apply Finset.sum_eq_zero
    intro g _
    simp [hai]

lemma head_value (hF : GoodF X q I P F) (hI : I ⊆ active X) (hanti : ∀ i, Antitone (X.value i))
    (i : Fin n) (hi : i ∈ I) :
    ∑ j ∈ (Finset.Icc 2 (bucketCount q m)).filter (fun j => j ≤ cutoff X q i),
        ∑ g ∈ P i ∩ bucket q m j, capped X i g ≤
      ∑ g ∈ head X q I P F i, capped X i g := by
  classical
  unfold head
  rw [Finset.sum_biUnion]
  · rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.sum_image]
    · rw [← req_filter_sum X q I P i hi j]
      apply Finset.sum_le_sum
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).1
      have h1 := ordinaryBucket_sub q m _ ((hF j hj).1 p hp')
      have h2 := ((mem_Req X q I P j p).mp hp').2.2.2
      have hjj : j - 1 < j := by simp only [Finset.mem_Icc] at hj; omega
      exact capped_anti X i (hI hi) (hanti i) (bucket_lt hjj h1 h2).le
    · intro a ha b hb hab
      exact (hF j hj).2 (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
  · intro a ha b hb hab
    simp only [Finset.disjoint_left, Finset.mem_image]
    rintro g ⟨p, hp, rfl⟩ ⟨p', hp', hpg⟩
    have h1 := (hF a ha).1 p (Finset.mem_filter.mp hp).1
    have h2 := (hF b hb).1 p' (Finset.mem_filter.mp hp').1
    rw [hpg] at h2
    exact hab (ordB_idx q ha hb h1 h2)

/-- Requests fit: the head requests plus scaled tail requests use at most the ordinary supply. -/
def ReqFit : Prop :=
  ∀ j ∈ Finset.Icc 2 (bucketCount q m),
    ((Req X q I P j).card : ℝ) + ((bucket q m j).card : ℝ) *
      ∑ i ∈ I.filter (fun i => cutoff X q i < j), tailFraction X q i (P i) ≤
      ((ordinaryBucket q m (j - 1)).card : ℝ)

lemma tail_fit (hF : GoodF X q I P F) (hfit : ReqFit X q I P) {j : ℕ}
    (hj : j ∈ Finset.Icc 2 (bucketCount q m)) :
    ((bucket q m j).card : ℝ) *
      ∑ i ∈ I.filter (fun i => cutoff X q i < j), tailFraction X q i (P i) ≤
      ((Uset X q I P F j).card : ℝ) := by
  have h1 := hfit j hj
  have h2 := card_U X q I P F hF hj
  have h3 : ((Uset X q I P F j).card : ℝ) + (Req X q I P j).card =
      (ordinaryBucket q m (j - 1)).card := by exact_mod_cast h2
  linarith

lemma lam_zero (hF : GoodF X q I P F) (hfit : ReqFit X q I P) (hI : I ⊆ active X)
    (hpos : ∀ j ∈ Finset.Icc 1 (bucketCount q m), 0 < (bucket q m j).card)
    {j : ℕ} (hj : j ∈ Finset.Icc 2 (bucketCount q m)) (i : Fin n) (hi : i ∈ I)
    (hc : cutoff X q i < j) (h0 : (Uset X q I P F j).card = 0) :
    tailFraction X q i (P i) = 0 := by
  classical
  have h1 := tail_fit X q I P F hF hfit hj
  rw [h0] at h1
  have hCj : (0 : ℝ) < (bucket q m j).card := by
    have : j ∈ Finset.Icc 1 (bucketCount q m) := by
      simp only [Finset.mem_Icc] at hj ⊢; omega
    exact_mod_cast hpos j this
  have hle : tailFraction X q i (P i) ≤
      ∑ i ∈ I.filter (fun i => cutoff X q i < j), tailFraction X q i (P i) :=
    Finset.single_le_sum (f := fun i => tailFraction X q i (P i))
      (fun k hk => tailFraction_nonneg X q k (hI (Finset.mem_filter.mp hk).1) (P k))
      (Finset.mem_filter.mpr ⟨hi, hc⟩)
  have hnn := tailFraction_nonneg X q i (hI hi) (P i)
  push_cast at h1
  nlinarith

lemma y_value (hF : GoodF X q I P F) (hfit : ReqFit X q I P) (hI : I ⊆ active X)
    (hanti : ∀ i, Antitone (X.value i))
    (hpos : ∀ j ∈ Finset.Icc 1 (bucketCount q m), 0 < (bucket q m j).card)
    (hH : 1 ≤ bucketCount q m) (i : Fin n) (hi : i ∈ I) :
    cappedValue X i (P i ∩ tail X q i) ≤ ∑ g, yfrac X q I P F i g * capped X i g := by
  classical
  set lam := tailFraction X q i (P i) with hlam
  have hcut := cutoff_bounds X q i hH
  unfold yfrac
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ j ∈ Finset.Icc 2 (bucketCount q m),
      (if cutoff X q i < j then lam * ∑ g ∈ bucket q m j, capped X i g else 0) ≤
      ∑ g, (if i ∈ I ∧ cutoff X q i < j ∧ g ∈ Uset X q I P F j then
        ((bucket q m j).card : ℝ) * lam / ((Uset X q I P F j).card : ℝ) else 0) * capped X i g := by
    intro j hj
    by_cases hc : cutoff X q i < j
    · simp only [hi, hc, true_and, if_true]
      simp_rw [ite_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
      apply tail_share
      · intro g hg g' hg'
        have h1 := ordinaryBucket_sub q m _ (U_sub X q I P F hg)
        have hjj : j - 1 < j := by simp only [Finset.mem_Icc] at hj; omega
        exact capped_anti X i (hI hi) (hanti i) (bucket_lt hjj h1 hg').le
      · exact tailFraction_nonneg X q i (hI hi) (P i)
      · exact lam_zero X q I P F hF hfit hI hpos hj i hi hc
    · simp [hc]
  refine le_trans ?_ (Finset.sum_le_sum hterm)
  rw [← Finset.sum_filter, ← Finset.mul_sum, ← tailFraction_mul X q i (hI hi) (P i), ← hlam]
  apply le_of_eq
  congr 1
  unfold cappedValue addVal tail
  rw [sum_biUnion_buckets]
  apply Finset.sum_congr
  · ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  · intro j _; rfl

lemma y_nonneg (hI : I ⊆ active X) (i : Fin n) (g : Fin m) : 0 ≤ yfrac X q I P F i g := by
  classical
  unfold yfrac
  apply Finset.sum_nonneg
  intro j _
  split_ifs with h
  · apply div_nonneg _ (by positivity)
    exact mul_nonneg (by positivity) (tailFraction_nonneg X q i (hI h.1) (P i))
  · exact le_rfl

lemma y_support (i : Fin n) (g : Fin m) (h : 0 < yfrac X q I P F i g) :
    ∃ j ∈ Finset.Icc 2 (bucketCount q m), i ∈ I ∧ cutoff X q i < j ∧ g ∈ Uset X q I P F j := by
  classical
  by_contra hne
  push Not at hne
  have : yfrac X q I P F i g = 0 := by
    unfold yfrac
    apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    exact hne j hj h1 h2 h3
  linarith

lemma col_sum (hF : GoodF X q I P F) (hfit : ReqFit X q I P) (g : Fin m) :
    ∑ i, yfrac X q I P F i g ≤ 1 := by
  classical
  unfold yfrac
  rw [Finset.sum_comm]
  have hterm : ∀ j ∈ Finset.Icc 2 (bucketCount q m),
      ∑ i, (if i ∈ I ∧ cutoff X q i < j ∧ g ∈ Uset X q I P F j then
        ((bucket q m j).card : ℝ) * tailFraction X q i (P i) / ((Uset X q I P F j).card : ℝ)
        else 0) ≤ if g ∈ Uset X q I P F j then 1 else 0 := by
    intro j hj
    by_cases hg : g ∈ Uset X q I P F j
    · simp only [hg, and_true, if_true]
      have hr : (0 : ℝ) < (Uset X q I P F j).card := by
        exact_mod_cast Finset.card_pos.mpr ⟨g, hg⟩
      rw [← Finset.sum_filter, ← Finset.sum_div, ← Finset.mul_sum, div_le_one hr]
      have hfe : Finset.univ.filter (fun i => i ∈ I ∧ cutoff X q i < j) =
          I.filter (fun i => cutoff X q i < j) := by
        ext i; simp
      rw [hfe]
      exact tail_fit X q I P F hF hfit hj
    · simp [hg]
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have : ((Finset.Icc 2 (bucketCount q m)).filter (fun j => g ∈ Uset X q I P F j)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    exact ordB_idx q ha.1 hb.1 (U_sub X q I P F ha.2) (U_sub X q I P F hb.2)
  exact_mod_cast this

end

end FSAA_REAL

open FSAA_REAL in
theorem solution {n m : ℕ} (X : Instance n m) (q : ℕ) (h : ConstructionAssumptions X q)
    (I : Finset (Fin n)) (hI : I ⊆ active X) (P : Fin n → Finset (Fin m))
    (hP : ∀ i ∈ I, Configuration X q i (P i))
    (hrequests : ∀ j ∈ Finset.Icc 2 (bucketCount q m),
      ∑ i ∈ I, request X q j i (P i) ≤ (ordinaryBucket q m (j - 1)).card) :
    ∃ B : Fin n → Finset (Fin m), PartialAllocation B ∧
      (∀ i, i ∉ I → B i = ∅) ∧
      (∀ i ∈ I, cappedValue X i (P i) ≤ cappedValue X i (B i)) ∧
      (∀ i ∈ I, B i ⊆ ordinary q m ∪ allBuffers q m) ∧
      ∀ i, Disjoint (B i) (reserve q m ∪ ordinaryBucket q m (bucketCount q m) ∪
        buffer q m (bucketCount q m)) := by
  classical
  obtain ⟨hqm, h2H, _, _, hcover, hcard, _, _⟩ := bucket_supply X q h
  have hH : 1 ≤ bucketCount q m := by omega
  have hm : 0 < m := by
    have : 16 ≤ q := h.2.1
    have : 0 < q ^ 2 := by positivity
    omega
  have hanti : ∀ i, Antitone (X.value i) := h.2.2.2.2.2
  have hpos : ∀ j ∈ Finset.Icc 1 (bucketCount q m), 0 < (bucket q m j).card :=
    fun j hj => (hcard j hj).1
  have hfit : ReqFit X q I P := by
    intro j hj
    rw [← request_sum_split]; exact hrequests j hj
  -- head injections
  have hFex : ∀ j, ∃ f : (Σ _ : Fin n, Fin m) → Fin m, j ∈ Finset.Icc 2 (bucketCount q m) →
      (∀ p ∈ Req X q I P j, f p ∈ ordinaryBucket q m (j - 1)) ∧ Set.InjOn f (Req X q I P j) := by
    intro j
    by_cases hj : j ∈ Finset.Icc 2 (bucketCount q m)
    · have hle : (Req X q I P j).card ≤ (ordinaryBucket q m (j - 1)).card := by
        have h1 := hfit j hj
        have h2 : 0 ≤ ((bucket q m j).card : ℝ) *
            ∑ i ∈ I.filter (fun i => cutoff X q i < j), tailFraction X q i (P i) :=
          mul_nonneg (by positivity) (Finset.sum_nonneg
            (fun i hi => tailFraction_nonneg X q i (hI (Finset.mem_filter.mp hi).1) (P i)))
        have : ((Req X q I P j).card : ℝ) ≤ (ordinaryBucket q m (j - 1)).card := by linarith
        exact_mod_cast this
      obtain ⟨f, hf1, hf2⟩ := inj_exists _ _ (fun p => p.2) hle
      exact ⟨f, fun _ => ⟨hf1, hf2⟩⟩
    · exact ⟨fun p => p.2, fun h => absurd h hj⟩
  choose F hF0 using hFex
  have hF : GoodF X q I P F := fun j hj => hF0 j hj
  -- buffer injections
  have hEex : ∀ k, ∃ e : Fin n → Fin m,
      (∀ i ∈ I.filter (fun i => cutoff X q i = k ∧ k < bucketCount q m), e i ∈ buffer q m k) ∧
      Set.InjOn e (I.filter (fun i => cutoff X q i = k ∧ k < bucketCount q m)) := by
    intro k
    apply inj_exists _ _ (fun _ => ⟨0, hm⟩)
    by_cases hk : k ∈ Finset.Ico 1 (bucketCount q m)
    · obtain ⟨hb1, hb2⟩ := enough_buffers X q h k hk
      rw [← hb2]
      refine le_trans (Finset.card_le_card ?_) hb1
      intro i hi
      simp only [Finset.mem_filter] at hi ⊢
      exact ⟨hI hi.1, hi.2.1⟩
    · have : I.filter (fun i => cutoff X q i = k ∧ k < bucketCount q m) = ∅ := by
        apply Finset.filter_false_of_mem
        rintro i _ ⟨hik, hkH⟩
        apply hk
        have := (cutoff_bounds X q i hH).1
        simp only [Finset.mem_Ico]; omega
      rw [this]; simp
  choose E hE1 hE2 using hEex
  set bufS : Fin n → Finset (Fin m) := fun i =>
    if cutoff X q i < bucketCount q m then {E (cutoff X q i) i} else ∅ with hbufS
  have hbuf_mem : ∀ i ∈ I, ∀ g ∈ bufS i, cutoff X q i < bucketCount q m ∧
      g = E (cutoff X q i) i ∧ g ∈ buffer q m (cutoff X q i) := by
    intro i hi g hg
    by_cases hc : cutoff X q i < bucketCount q m
    · simp only [hbufS, hc, if_true, Finset.mem_singleton] at hg
      refine ⟨hc, hg, ?_⟩
      rw [hg]
      exact hE1 _ i (Finset.mem_filter.mpr ⟨hi, rfl, hc⟩)
    · simp [hbufS, hc] at hg
  have hbuf_prop : ∀ i ∈ I, ∀ g ∈ bufS i, g ∈ allBuffers q m ∧ g ∉ ordinary q m ∧
      g ∉ reserve q m ∧ g ∉ bucket q m (bucketCount q m) := by
    intro i hi g hg
    obtain ⟨hc, _, hgb⟩ := hbuf_mem i hi g hg
    have hcI : cutoff X q i ∈ Finset.Icc 1 (bucketCount q m) := by
      have := (cutoff_bounds X q i hH).1
      simp only [Finset.mem_Icc]; omega
    have hall := buffer_sub_all q m _ hcI hgb
    refine ⟨hall, fun ho => ((mem_ordinary q m g).mp ho).2 hall,
      buffer_not_reserve q m _ hgb, fun hgH => ?_⟩
    have := bucket_eq_of_mem (buffer_sub_bucket q m _ hgb) hgH
    omega
  have hbuf_disj : ∀ i ∈ I, ∀ k ∈ I, i ≠ k → Disjoint (bufS i) (bufS k) := by
    intro i hi k hk hik
    rw [Finset.disjoint_left]
    intro g hgi hgk
    obtain ⟨hci, hgi1, hgi2⟩ := hbuf_mem i hi g hgi
    obtain ⟨hck, hgk1, hgk2⟩ := hbuf_mem k hk g hgk
    have hcc := bucket_eq_of_mem (buffer_sub_bucket q m _ hgi2) (buffer_sub_bucket q m _ hgk2)
    apply hik
    apply hE2 (cutoff X q i) (Finset.mem_filter.mpr ⟨hi, rfl, hci⟩)
      (Finset.mem_filter.mpr ⟨hk, hcc.symm, hci⟩)
    rw [← hgi1, hcc, ← hgk1]
  -- rounding data
  set u : Fin n → Fin m → ℝ := fun i g => if i ∈ I then capped X i g else 0 with hudef
  have hu : ∀ i g, 0 ≤ u i g := by
    intro i g
    simp only [hudef]
    split_ifs with hi
    · exact capped_nonneg X i (hI hi) g
    · exact le_rfl
  set loss : Fin n → ℝ := fun i => ∑ g ∈ bufS i, u i g with hlossdef
  have hloss : ∀ i, 0 ≤ loss i := fun i => Finset.sum_nonneg (fun g _ => hu i g)
  have hy : FractionalAllocation (yfrac X q I P F) :=
    ⟨fun i g => y_nonneg X q I P F hI i g, fun g => col_sum X q I P F hF hfit g⟩
  have hbound : ∀ i g, 0 < yfrac X q I P F i g → u i g ≤ loss i := by
    intro i g hyg
    obtain ⟨j, hj, hiI, hc, hgU⟩ := y_support X q I P F i g hyg
    have hjH := (Finset.mem_Icc.mp hj).2
    have hcH : cutoff X q i < bucketCount q m := lt_of_lt_of_le hc hjH
    have hloss_eq : loss i = capped X i (E (cutoff X q i) i) := by
      simp only [hlossdef, hbufS, hcH, if_true, Finset.sum_singleton, hudef, hiI]
    rw [hloss_eq]
    simp only [hudef, hiI, if_true]
    have he := hE1 _ i (Finset.mem_filter.mpr ⟨hiI, rfl, hcH⟩)
    have hg := U_sub X q I P F hgU
    have hcI : cutoff X q i ∈ Finset.Icc 1 (bucketCount q m) := by
      have := (cutoff_bounds X q i hH).1
      simp only [Finset.mem_Icc]; omega
    have hlt : E (cutoff X q i) i < g := by
      by_cases hjc : j - 1 = cutoff X q i
      · rw [hjc] at hg
        exact buffer_lt_ordinary q m _ hcI he hg
      · exact bucket_lt (by omega) (buffer_sub_bucket q m _ he) (ordinaryBucket_sub q m _ hg)
    exact capped_anti X i (hI hiI) (hanti i) hlt.le
  obtain ⟨D, _, hout⟩ := faithful_rounding u hu (yfrac X q I P F) hy loss hloss hbound
  have hApos : ∃ A, 0 < D.weight A := by
    by_contra hne
    push Not at hne
    have h1 := D.total
    have h2 : ∑ a, D.weight a ≤ 0 := Finset.sum_nonpos (fun a _ => hne a)
    linarith
  obtain ⟨A, hAw⟩ := hApos
  obtain ⟨hApart, hA⟩ := hout A hAw
  have hA_prop : ∀ i, ∀ g ∈ A i, i ∈ I ∧ g ∉ Hd X q I P F ∧ g ∈ ordinary q m ∧
      g ∉ bucket q m (bucketCount q m) := by
    intro i g hg
    obtain ⟨j, hj, hiI, _, hgU⟩ := y_support X q I P F i g ((hA i).1 g hg)
    have hlow := low_ord q hj (U_sub X q I P F hgU)
    exact ⟨hiI, Finset.disjoint_left.mp (U_disj_Hd X q I P F) hgU, hlow.1, hlow.2⟩
  have hhead_prop : ∀ i, ∀ g ∈ head X q I P F i, g ∈ Hd X q I P F ∧ g ∈ ordinary q m ∧
      g ∉ bucket q m (bucketCount q m) := by
    intro i g hg
    have := head_sub_Hd X q I P F i hg
    exact ⟨this, Hd_low X q I P F hF this⟩
  refine ⟨fun i => if i ∈ I then head X q I P F i ∪ A i ∪ bufS i else ∅, ?_, ?_, ?_, ?_, ?_⟩
  · -- disjointness
    intro i k hik
    by_cases hi : i ∈ I
    swap
    · simp [hi]
    by_cases hk : k ∈ I
    swap
    · simp [hk]
    simp only [hi, hk, if_true]
    rw [Finset.disjoint_left]
    intro g hgi hgk
    simp only [Finset.mem_union] at hgi hgk
    rcases hgi with (hgi | hgi) | hgi <;> rcases hgk with (hgk | hgk) | hgk
    · exact Finset.disjoint_left.mp (head_disj X q I P F hF hik) hgi hgk
    · exact (hA_prop k g hgk).2.1 (hhead_prop i g hgi).1
    · exact (hbuf_prop k hk g hgk).2.1 (hhead_prop i g hgi).2.1
    · exact (hA_prop i g hgi).2.1 (hhead_prop k g hgk).1
    · exact Finset.disjoint_left.mp (hApart i k hik) hgi hgk
    · exact (hbuf_prop k hk g hgk).2.1 (hA_prop i g hgi).2.2.1
    · exact (hbuf_prop i hi g hgi).2.1 (hhead_prop k g hgk).2.1
    · exact (hbuf_prop i hi g hgi).2.1 (hA_prop k g hgk).2.2.1
    · exact Finset.disjoint_left.mp (hbuf_disj i hi k hk hik) hgi hgk
  · intro i hi; simp [hi]
  · -- value
    intro i hi
    simp only [hi, if_true]
    have hd1 : Disjoint (head X q I P F i) (A i) := by
      rw [Finset.disjoint_left]
      intro g hg hgA
      exact (hA_prop i g hgA).2.1 (hhead_prop i g hg).1
    have hd2 : Disjoint (head X q I P F i ∪ A i) (bufS i) := by
      rw [Finset.disjoint_left]
      intro g hg hgb
      rcases Finset.mem_union.mp hg with hg | hg
      · exact (hbuf_prop i hi g hgb).2.1 (hhead_prop i g hg).2.1
      · exact (hbuf_prop i hi g hgb).2.1 (hA_prop i g hg).2.2.1
    have hval_split : cappedValue X i (head X q I P F i ∪ A i ∪ bufS i) =
        ∑ g ∈ head X q I P F i, capped X i g + ∑ g ∈ A i, capped X i g +
          ∑ g ∈ bufS i, capped X i g := by
      unfold cappedValue addVal
      rw [Finset.sum_union hd2, Finset.sum_union hd1]
    have hAval := (hA i).2
    have huI : ∀ g, u i g = capped X i g := fun g => by simp [hudef, hi]
    simp only [hlossdef, huI] at hAval
    have hhv := head_value X q I P F hF hI hanti i hi
    have hyv := y_value X q I P F hF hfit hI hanti hpos hH i hi
    -- decompose the configuration value
    have hP1 : P i ∩ bucket q m 1 = ∅ := by
      rw [← Finset.disjoint_iff_inter_eq_empty]; exact (hP i hi).2
    have hPdec : cappedValue X i (P i) =
        ∑ j ∈ (Finset.Icc 2 (bucketCount q m)).filter (fun j => j ≤ cutoff X q i),
          ∑ g ∈ P i ∩ bucket q m j, capped X i g +
        cappedValue X i (P i ∩ tail X q i) := by
      have e1 : cappedValue X i (P i) = ∑ j ∈ Finset.Icc 1 (bucketCount q m),
          ∑ g ∈ P i ∩ bucket q m j, capped X i g := by
        unfold cappedValue addVal
        rw [← sum_over_buckets, hcover, Finset.inter_univ]
      have e2 : cappedValue X i (P i ∩ tail X q i) =
          ∑ j ∈ (Finset.Icc 1 (bucketCount q m)).filter (fun j => ¬ j ≤ cutoff X q i),
            ∑ g ∈ P i ∩ bucket q m j, capped X i g := by
        unfold cappedValue addVal tail
        rw [sum_over_buckets]
        apply Finset.sum_congr
        · ext j; simp only [Finset.mem_filter, not_le]
        · intro j _; rfl
      have e3 : ∑ j ∈ (Finset.Icc 1 (bucketCount q m)).filter (fun j => j ≤ cutoff X q i),
            ∑ g ∈ P i ∩ bucket q m j, capped X i g =
          ∑ j ∈ (Finset.Icc 2 (bucketCount q m)).filter (fun j => j ≤ cutoff X q i),
            ∑ g ∈ P i ∩ bucket q m j, capped X i g := by
        symm
        apply Finset.sum_subset
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
          omega
        · intro j hj hnj
          simp only [Finset.mem_filter, Finset.mem_Icc] at hj hnj
          have : j = 1 := by omega
          rw [this, hP1, Finset.sum_empty]
      rw [e1, e2, ← e3, Finset.sum_filter_add_sum_filter_not]
    rw [hPdec, hval_split]
    linarith
  · -- containment
    intro i hi
    simp only [hi, if_true]
    intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · rcases Finset.mem_union.mp hg with hg | hg
      · exact Finset.mem_union_left _ (hhead_prop i g hg).2.1
      · exact Finset.mem_union_left _ (hA_prop i g hg).2.2.1
    · exact Finset.mem_union_right _ (hbuf_prop i hi g hg).1
  · -- avoidance
    intro i
    by_cases hi : i ∈ I
    swap
    · simp [hi]
    simp only [hi, if_true]
    have key : ∀ g, g ∈ head X q I P F i ∪ A i ∪ bufS i →
        g ∉ reserve q m ∧ g ∉ bucket q m (bucketCount q m) := by
      intro g hg
      rcases Finset.mem_union.mp hg with hg | hg
      · rcases Finset.mem_union.mp hg with hg | hg
        · exact ⟨((mem_ordinary q m g).mp (hhead_prop i g hg).2.1).1, (hhead_prop i g hg).2.2⟩
        · exact ⟨((mem_ordinary q m g).mp (hA_prop i g hg).2.2.1).1, (hA_prop i g hg).2.2.2⟩
      · exact ⟨(hbuf_prop i hi g hg).2.2.1, (hbuf_prop i hi g hg).2.2.2⟩
    rw [Finset.disjoint_left]
    intro g hg hg2
    obtain ⟨k1, k2⟩ := key g hg
    simp only [Finset.mem_union] at hg2
    rcases hg2 with (hg2 | hg2) | hg2
    · exact k1 hg2
    · exact k2 (ordinaryBucket_sub q m _ hg2)
    · exact k2 (buffer_sub_bucket q m _ hg2)

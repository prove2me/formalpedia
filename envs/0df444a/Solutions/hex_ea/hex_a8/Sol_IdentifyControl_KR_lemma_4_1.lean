-- Prove2me | solution 1 for IdentifyControl.KR.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:01:11.771613+00:00
-- url     : https://prove2.me/submissions/f2a07c8e-fdfc-4396-ab9c-335de435c48a

import Theorems.hex_2f.hex_98.Thm_IdentifyControl_KR_lemma_2_7
import Theorems.hex_79.hex_99.Thm_IdentifyControl_KR_theorem_2_3_mono
import Theorems.hex_50.hex_c6.Thm_IdentifyControl_KR_lemma_2_9_two
import Theorems.hex_42.hex_b2.Thm_IdentifyControl_KR_theorem_2_6

set_option autoImplicit false

-- ===== Solutions/IC41A.lean =====
section

set_option autoImplicit false

/-! # Biased measures on finite universes: product formula and elementary bounds -/

namespace IC41

open IdentifyControl.KR Finset

section general
variable {α : Type} [DecidableEq α]

/-- weight of a set `H ⊆ S` -/
noncomputable def w (p : ℝ) (S H : Finset α) : ℝ := p ^ H.card * (1 - p) ^ (S.card - H.card)

lemma muS_eq (p : ℝ) (S : Finset α) (𝓗 : Finset (Finset α)) :
    muS p S 𝓗 = ∑ H ∈ S.powerset.filter (· ∈ 𝓗), w p S H := by
  unfold muS w
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext H; simp [and_comm]

lemma muS_eq_ite (p : ℝ) (S : Finset α) (𝓗 : Finset (Finset α)) :
    muS p S 𝓗 = ∑ H ∈ S.powerset, if H ∈ 𝓗 then w p S H else 0 := by
  rw [muS_eq, Finset.sum_filter]

lemma muS_pfilter (p : ℝ) (S : Finset α) (P : Finset α → Prop) [DecidablePred P] :
    muS p S (S.powerset.filter P) = ∑ H ∈ S.powerset, if P H then w p S H else 0 := by
  rw [muS_eq_ite]
  apply Finset.sum_congr rfl
  intro H hH
  simp only [Finset.mem_filter, hH, true_and]

lemma w_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S H : Finset α) : 0 ≤ w p S H := by
  unfold w
  exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

lemma sum_w (p : ℝ) (S : Finset α) : ∑ H ∈ S.powerset, w p S H = 1 := by
  unfold w
  rw [Finset.sum_pow_mul_eq_add_pow]
  simp

lemma muS_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset α) (𝓗 : Finset (Finset α)) :
    0 ≤ muS p S 𝓗 := by
  rw [muS_eq]
  exact Finset.sum_nonneg (fun H _ => w_nonneg hp0 hp1 S H)

lemma muS_le_muS {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset α) {𝓗 𝓗' : Finset (Finset α)}
    (h : ∀ H, H ⊆ S → H ∈ 𝓗 → H ∈ 𝓗') : muS p S 𝓗 ≤ muS p S 𝓗' := by
  rw [muS_eq_ite, muS_eq_ite]
  apply Finset.sum_le_sum
  intro H hH
  rw [Finset.mem_powerset] at hH
  by_cases h1 : H ∈ 𝓗
  · rw [if_pos h1, if_pos (h H hH h1)]
  · rw [if_neg h1]
    split_ifs
    · exact w_nonneg hp0 hp1 S H
    · exact le_rfl

lemma muS_congr (p : ℝ) (S : Finset α) {𝓗 𝓗' : Finset (Finset α)}
    (h : ∀ H, H ⊆ S → (H ∈ 𝓗 ↔ H ∈ 𝓗')) : muS p S 𝓗 = muS p S 𝓗' := by
  rw [muS_eq_ite, muS_eq_ite]
  apply Finset.sum_congr rfl
  intro H hH
  rw [Finset.mem_powerset] at hH
  by_cases h1 : H ∈ 𝓗
  · rw [if_pos h1, if_pos ((h H hH).1 h1)]
  · rw [if_neg h1, if_neg (fun h2 => h1 ((h H hH).2 h2))]

lemma muS_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset α) (𝓗 : Finset (Finset α)) :
    muS p S 𝓗 ≤ 1 := by
  rw [muS_eq_ite, ← sum_w p S]
  apply Finset.sum_le_sum
  intro H _
  split_ifs
  · exact le_rfl
  · exact w_nonneg hp0 hp1 S H

/-- the measure of the complement -/
lemma muS_compl (p : ℝ) (S : Finset α) (𝓗 : Finset (Finset α)) :
    muS p S (S.powerset.filter (· ∉ 𝓗)) = 1 - muS p S 𝓗 := by
  rw [muS_pfilter, muS_eq_ite, ← sum_w p S, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro H _
  by_cases h : H ∈ 𝓗 <;> simp [h]

lemma muS_union_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset α) (𝓗₁ 𝓗₂ : Finset (Finset α)) :
    muS p S (𝓗₁ ∪ 𝓗₂) ≤ muS p S 𝓗₁ + muS p S 𝓗₂ := by
  rw [muS_eq_ite, muS_eq_ite, muS_eq_ite, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro H _
  have := w_nonneg hp0 hp1 S H
  by_cases h1 : H ∈ 𝓗₁ <;> by_cases h2 : H ∈ 𝓗₂ <;> simp [h1, h2] <;> linarith

lemma muS_inter_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset α) (𝓗₁ 𝓗₂ : Finset (Finset α)) :
    muS p S 𝓗₁ + muS p S 𝓗₂ - 1 ≤ muS p S (𝓗₁ ∩ 𝓗₂) := by
  rw [muS_eq_ite, muS_eq_ite, muS_eq_ite, ← sum_w p S, sub_le_iff_le_add, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro H _
  have := w_nonneg hp0 hp1 S H
  by_cases h1 : H ∈ 𝓗₁ <;> by_cases h2 : H ∈ 𝓗₂ <;> simp [h1, h2] <;> linarith

lemma muS_sdiff {p : ℝ} (S : Finset α) {𝓗 𝓗' : Finset (Finset α)} (h : 𝓗' ⊆ 𝓗) :
    muS p S (𝓗 \ 𝓗') = muS p S 𝓗 - muS p S 𝓗' := by
  rw [eq_sub_iff_add_eq, muS_eq_ite, muS_eq_ite, muS_eq_ite, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro H _
  by_cases h1 : H ∈ 𝓗'
  · simp [h1, h h1]
  · simp [h1]

/-- **product formula** for a universe split into two disjoint parts -/
lemma muS_prod (p : ℝ) (A B : Finset α) (hAB : Disjoint A B) (𝓖 : Finset (Finset α)) :
    muS p (A ∪ B) 𝓖 =
      ∑ U ∈ A.powerset, w p A U * muS p B (B.powerset.filter fun D => U ∪ D ∈ 𝓖) := by
  have hR : ∀ U ∈ A.powerset, w p A U * muS p B (B.powerset.filter fun D => U ∪ D ∈ 𝓖) =
      ∑ D ∈ B.powerset, if U ∪ D ∈ 𝓖 then w p A U * w p B D else 0 := by
    intro U _
    rw [muS_pfilter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro D _
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hR, ← Finset.sum_product', muS_eq_ite]
  apply Finset.sum_nbij' (fun H => (H ∩ A, H ∩ B)) (fun x => x.1 ∪ x.2)
  · intro H hH
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset]
    exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset] at hx ⊢
    exact Finset.union_subset_union hx.1 hx.2
  · intro H hH
    simp only [Finset.mem_coe, Finset.mem_powerset] at hH
    rw [← Finset.inter_union_distrib_left]
    exact Finset.inter_eq_left.2 hH
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset] at hx
    have h1 : (x.1 ∪ x.2) ∩ A = x.1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hx.1]
      have : x.2 ∩ A = ∅ := by
        rw [← Finset.disjoint_iff_inter_eq_empty]
        exact (hAB.mono_right hx.2).symm
      rw [this, Finset.union_empty]
    have h2 : (x.1 ∪ x.2) ∩ B = x.2 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hx.2]
      have : x.1 ∩ B = ∅ := by
        rw [← Finset.disjoint_iff_inter_eq_empty]
        exact hAB.mono_left hx.1
      rw [this, Finset.empty_union]
    rw [h1, h2]
  · intro H hH
    simp only [Finset.mem_coe, Finset.mem_powerset] at hH
    have hU : H ∩ A ∪ H ∩ B = H := by
      rw [← Finset.inter_union_distrib_left]; exact Finset.inter_eq_left.2 hH
    simp only [hU]
    split_ifs
    · unfold w
      have hc : H.card = (H ∩ A).card + (H ∩ B).card := by
        rw [← Finset.card_union_of_disjoint, hU]
        exact hAB.mono Finset.inter_subset_right Finset.inter_subset_right
      have hcA : (H ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
      have hcB : (H ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
      rw [Finset.card_union_of_disjoint hAB, hc]
      rw [show A.card + B.card - ((H ∩ A).card + (H ∩ B).card) =
        (A.card - (H ∩ A).card) + (B.card - (H ∩ B).card) by omega, pow_add, pow_add]
      ring
    · rfl

/-- membership depending only on the part inside `B₁` -/
lemma muS_indep (p : ℝ) (B₁ B₂ : Finset α) (hB : Disjoint B₁ B₂) (𝓚 : Finset (Finset α))
    (h : ∀ D, D ⊆ B₁ ∪ B₂ → (D ∈ 𝓚 ↔ D ∩ B₁ ∈ 𝓚)) :
    muS p (B₁ ∪ B₂) 𝓚 = muS p B₁ 𝓚 := by
  rw [muS_prod p B₁ B₂ hB, muS_eq_ite]
  apply Finset.sum_congr rfl
  intro H hH
  rw [Finset.mem_powerset] at hH
  have : ∀ E, E ⊆ B₂ → (H ∪ E ∈ 𝓚 ↔ H ∈ 𝓚) := by
    intro E hE
    have hsub : H ∪ E ⊆ B₁ ∪ B₂ := Finset.union_subset_union hH hE
    rw [h _ hsub]
    have : (H ∪ E) ∩ B₁ = H := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hH]
      have : E ∩ B₁ = ∅ := by
        rw [← Finset.disjoint_iff_inter_eq_empty]
        exact (hB.mono_right hE).symm
      rw [this, Finset.union_empty]
    rw [this]
  by_cases hK : H ∈ 𝓚
  · rw [if_pos hK]
    have : B₂.powerset.filter (fun E => H ∪ E ∈ 𝓚) = B₂.powerset := by
      apply Finset.filter_true_of_mem
      intro E hE
      exact (this E (Finset.mem_powerset.1 hE)).2 hK
    rw [this]
    have h1 : muS p B₂ B₂.powerset = 1 := by
      rw [muS_eq_ite, ← sum_w p B₂]
      apply Finset.sum_congr rfl
      intro E hE; rw [if_pos hE]
    rw [h1, mul_one]
  · rw [if_neg hK]
    have : B₂.powerset.filter (fun E => H ∪ E ∈ 𝓚) = ∅ := by
      apply Finset.filter_false_of_mem
      intro E hE
      exact fun h' => hK ((this E (Finset.mem_powerset.1 hE)).1 h')
    rw [this]
    simp [muS]

end general

section finN
variable {N : ℕ}

lemma muS_univ (p : ℝ) (𝓕 : Finset (Finset (Fin N))) : muS p Finset.univ 𝓕 = muP p 𝓕 := by
  unfold muS muP
  rw [Finset.card_univ, Fintype.card_fin]
  congr 1
  apply Finset.filter_true_of_mem
  intro F _; exact Finset.subset_univ F

end finN

end IC41

end

-- ===== Solutions/IC41B.lean =====
section

set_option autoImplicit false

/-! # Khot–Regev Lemma 4.3: a restriction of the family is almost everything on `R'` -/

namespace IC41

open IdentifyControl.KR Finset

variable {N : ℕ}

lemma mem_sd_of {𝓕 𝓕c : Finset (Finset (Fin N))} {F : Finset (Fin N)} (h1 : F ∈ 𝓕c) (h2 : F ∉ 𝓕) :
    F ∈ symmDiff 𝓕 𝓕c := by
  rw [Finset.mem_symmDiff]; exact Or.inr ⟨h1, h2⟩

lemma mem_sd_of' {𝓕 𝓕c : Finset (Finset (Fin N))} {F : Finset (Fin N)} (h1 : F ∈ 𝓕) (h2 : F ∉ 𝓕c) :
    F ∈ symmDiff 𝓕 𝓕c := by
  rw [Finset.mem_symmDiff]; exact Or.inl ⟨h1, h2⟩

/-- **Lemma 4.3** of Khot–Regev (one side). -/
theorem side {δ p0 p1 η η0 : ℝ} {t0 : ℕ} (hδ : 0 < δ) (hη : η = δ / 32)
    (hp0 : 0 < p0) (hp01 : p0 < p1) (hp1 : p1 < 1 / 2)
    (hη0 : η0 * t0 ≤ η * p0 ^ t0) (hη0pos : 0 ≤ η0)
    (𝓕 𝓕c : Finset (Finset (Fin N))) (hmono : ∀ F ∈ 𝓕, ∀ G, F ⊆ G → G ∈ 𝓕)
    (hμ : δ / 2 ≤ muP p1 𝓕)
    (C1 : Finset (Fin N)) (hcore : ∀ F G : Finset (Fin N), F ∩ C1 = G ∩ C1 → (F ∈ 𝓕c ↔ G ∈ 𝓕c))
    (hsd : muP p1 (symmDiff 𝓕 𝓕c) < η)
    (C2 : Finset (Fin N)) (hC2 : C2.card ≤ t0) (hdisj : Disjoint C1 C2)
    (hinf : ∀ j ∈ C2, inflP p1 𝓕 j < η0) :
    ∃ U0 ⊆ C1, 1 - 8 * η / δ ≤
      muS p1 (univ \ (C1 ∪ C2)) ((univ \ (C1 ∪ C2)).powerset.filter fun H => U0 ∪ H ∈ 𝓕) := by
  have hp1pos : 0 < p1 := lt_trans hp0 hp01
  have hpa : 0 ≤ p1 := hp1pos.le
  have hpb : p1 ≤ 1 := by linarith
  set 𝓕' := 𝓕.filter (fun F => F \ C2 ∈ 𝓕) with h𝓕'
  have hmem' : ∀ F, F ∈ 𝓕' ↔ F \ C2 ∈ 𝓕 := by
    intro F
    rw [h𝓕', Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hmono _ h F Finset.sdiff_subset, h⟩⟩
  -- Lemma 2.7
  have h27 : muP p1 𝓕 - η0 * C2.card / (min p1 (1 - p1)) ^ C2.card ≤ muP p1 𝓕' :=
    lemma_2_7 𝓕 hmono η0 p1 hp1pos (by linarith) C2 hinf
  have hmin : min p1 (1 - p1) = p1 := min_eq_left (by linarith)
  rw [hmin] at h27
  have hbound : η0 * C2.card / p1 ^ C2.card ≤ η := by
    have hpow : p0 ^ t0 ≤ p1 ^ C2.card :=
      (pow_le_pow_of_le_one hp0.le (by linarith) hC2).trans (pow_le_pow_left₀ hp0.le hp01.le _)
    have hpos : 0 < p1 ^ C2.card := pow_pos hp1pos _
    rw [div_le_iff₀ hpos]
    have hηnn : 0 ≤ η := by rw [hη]; positivity
    calc η0 * C2.card ≤ η0 * t0 := by
          apply mul_le_mul_of_nonneg_left _ hη0pos; exact_mod_cast hC2
      _ ≤ η * p0 ^ t0 := hη0
      _ ≤ η * p1 ^ C2.card := mul_le_mul_of_nonneg_left hpow hηnn
  have hA : muP p1 𝓕 - η ≤ muP p1 𝓕' := by linarith
  -- work on the universe `U`
  set U : Finset (Fin N) := Finset.univ with hU
  have hS : ∀ 𝓖 : Finset (Finset (Fin N)), muP p1 𝓖 = muS p1 U 𝓖 := fun 𝓖 => (muS_univ p1 𝓖).symm
  simp only [hS] at hA hμ hsd
  have hF'sub : 𝓕' ⊆ 𝓕 := Finset.filter_subset _ _
  have hdiff : muS p1 U (𝓕 \ 𝓕') ≤ η := by rw [muS_sdiff U hF'sub]; linarith
  have hB : muS p1 U (𝓕c \ 𝓕') < 2 * η := by
    have h1 : muS p1 U (𝓕c \ 𝓕') ≤ muS p1 U (symmDiff 𝓕 𝓕c ∪ (𝓕 \ 𝓕')) := by
      apply muS_le_muS hpa hpb
      intro F _ hF
      rw [Finset.mem_sdiff] at hF
      rw [Finset.mem_union]
      by_cases h : F ∈ 𝓕
      · exact Or.inr (Finset.mem_sdiff.2 ⟨h, hF.2⟩)
      · exact Or.inl (mem_sd_of hF.1 h)
    have h2 := muS_union_le hpa hpb U (symmDiff 𝓕 𝓕c) (𝓕 \ 𝓕')
    linarith
  have hC : δ / 4 ≤ muS p1 U 𝓕c := by
    have h1 : muS p1 U 𝓕 ≤ muS p1 U (𝓕c ∪ symmDiff 𝓕 𝓕c) := by
      apply muS_le_muS hpa hpb
      intro F _ hF
      rw [Finset.mem_union]
      by_cases h : F ∈ 𝓕c
      · exact Or.inl h
      · exact Or.inr (mem_sd_of' hF h)
    have h2 := muS_union_le hpa hpb U 𝓕c (symmDiff 𝓕 𝓕c)
    rw [hη] at hsd
    linarith
  -- product decomposition over `U = C1 ∪ R1`
  set R1 := U \ C1 with hR1
  have hUC : U = C1 ∪ R1 := by rw [hR1, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hdisjR : Disjoint C1 R1 := Finset.disjoint_sdiff
  have hcoreV : ∀ V, V ⊆ C1 → ∀ D, D ⊆ R1 → (V ∪ D ∈ 𝓕c ↔ V ∈ 𝓕c) := by
    intro V hV D hD
    apply hcore
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hV]
    have : D ∩ C1 = ∅ := by
      rw [← Finset.disjoint_iff_inter_eq_empty]; exact (hdisjR.mono_right hD).symm
    rw [this, Finset.union_empty]
  set a : Finset (Fin N) → ℝ := fun V => muS p1 R1 (R1.powerset.filter fun D => V ∪ D ∉ 𝓕') with ha
  have hdec1 : muS p1 U (𝓕c \ 𝓕') = ∑ V ∈ C1.powerset, w p1 C1 V * (if V ∈ 𝓕c then a V else 0) := by
    rw [hUC, muS_prod p1 C1 R1 hdisjR]
    apply Finset.sum_congr rfl
    intro V hV
    rw [Finset.mem_powerset] at hV
    congr 1
    split_ifs with hVc
    · apply muS_congr
      intro D hD
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_sdiff, hD, true_and,
        (hcoreV V hV D hD).2 hVc]
    · have : R1.powerset.filter (fun D => V ∪ D ∈ 𝓕c \ 𝓕') = ∅ := by
        apply Finset.filter_false_of_mem
        intro D hD
        rw [Finset.mem_sdiff]
        exact fun h => hVc ((hcoreV V hV D (Finset.mem_powerset.1 hD)).1 h.1)
      rw [this]; simp [muS]
  have hdec2 : muS p1 U 𝓕c = ∑ V ∈ C1.powerset, w p1 C1 V * (if V ∈ 𝓕c then 1 else 0) := by
    rw [hUC, muS_prod p1 C1 R1 hdisjR]
    apply Finset.sum_congr rfl
    intro V hV
    rw [Finset.mem_powerset] at hV
    congr 1
    split_ifs with hVc
    · have : R1.powerset.filter (fun D => V ∪ D ∈ 𝓕c) = R1.powerset := by
        apply Finset.filter_true_of_mem
        intro D hD
        exact (hcoreV V hV D (Finset.mem_powerset.1 hD)).2 hVc
      rw [this, muS_eq_ite, ← sum_w p1 R1]
      apply Finset.sum_congr rfl
      intro E hE; rw [if_pos hE]
    · have : R1.powerset.filter (fun D => V ∪ D ∈ 𝓕c) = ∅ := by
        apply Finset.filter_false_of_mem
        intro D hD
        exact fun h => hVc ((hcoreV V hV D (Finset.mem_powerset.1 hD)).1 h)
      rw [this]; simp [muS]
  -- choose `U0`
  have hδ8 : 0 < 8 * η / δ := by rw [hη]; positivity
  obtain ⟨V0, hV0, hV0c, haV0⟩ : ∃ V0 ∈ C1.powerset, V0 ∈ 𝓕c ∧ a V0 ≤ 8 * η / δ := by
    by_contra hcon
    push Not at hcon
    have hge : (8 * η / δ) * muS p1 U 𝓕c ≤ muS p1 U (𝓕c \ 𝓕') := by
      rw [hdec1, hdec2, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro V hV
      have hw := w_nonneg hpa hpb C1 V
      split_ifs with hVc
      · have := (hcon V hV hVc).le
        nlinarith
      · simp
    have : (8 * η / δ) * (δ / 4) ≤ (8 * η / δ) * muS p1 U 𝓕c :=
      mul_le_mul_of_nonneg_left hC hδ8.le
    have e : (8 * η / δ) * (δ / 4) = 2 * η := by field_simp; ring
    linarith
  rw [Finset.mem_powerset] at hV0
  refine ⟨V0, hV0, ?_⟩
  -- complement and independence
  set R' := U \ (C1 ∪ C2) with hR'
  set 𝓚 := R1.powerset.filter fun D => V0 ∪ D ∈ 𝓕' with h𝓚
  have hK1 : 1 - 8 * η / δ ≤ muS p1 R1 𝓚 := by
    have hc := muS_compl p1 R1 𝓚
    have : muS p1 R1 (R1.powerset.filter (· ∉ 𝓚)) = a V0 := by
      apply muS_congr
      intro D hD
      simp [h𝓚, hD]
    linarith
  have hR1eq : R1 = R' ∪ C2 := by
    ext x
    simp only [hR1, hR', hU, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and, not_or]
    constructor
    · intro hx; by_cases h2 : x ∈ C2
      · exact Or.inr h2
      · exact Or.inl ⟨hx, h2⟩
    · rintro (⟨h1, -⟩ | h2)
      · exact h1
      · exact fun h1 => Finset.disjoint_left.1 hdisj h1 h2
  have hdisj' : Disjoint R' C2 := by
    rw [hR']; exact Finset.disjoint_left.2 (fun x hx h2 => by
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hx; exact hx.2.2 h2)
  have hkey : ∀ D, D ⊆ R' ∪ C2 → (V0 ∪ D) \ C2 = V0 ∪ (D ∩ R') := by
    intro D hD
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ⟨hx | hx, hx2⟩
      · exact Or.inl hx
      · right; refine ⟨hx, ?_⟩
        rcases Finset.mem_union.1 (hD hx) with h | h
        · exact h
        · exact absurd h hx2
    · rintro (hx | ⟨hx, hxR⟩)
      · exact ⟨Or.inl hx, fun h2 => Finset.disjoint_left.1 hdisj (hV0 hx) h2⟩
      · exact ⟨Or.inr hx, fun h2 => Finset.disjoint_left.1 hdisj' hxR h2⟩
  have hkey' : ∀ D, D ⊆ R' ∪ C2 → (V0 ∪ (D ∩ R')) \ C2 = V0 ∪ (D ∩ R') := by
    intro D hD
    have := hkey (D ∩ R') (Finset.inter_subset_right.trans Finset.subset_union_left)
    rw [this, Finset.inter_assoc, Finset.inter_self]
  have hind : muS p1 (R' ∪ C2) 𝓚 = muS p1 R' 𝓚 := by
    apply muS_indep p1 R' C2 hdisj' 𝓚
    intro D hD
    have hD1 : D ⊆ R1 := hR1eq ▸ hD
    have hD2 : D ∩ R' ⊆ R1 := hR1eq ▸ (Finset.inter_subset_right.trans Finset.subset_union_left)
    simp only [h𝓚, Finset.mem_filter, Finset.mem_powerset, hD1, hD2, true_and, hmem', hkey D hD,
      hkey' D hD]
  rw [hR1eq] at hK1
  rw [hind] at hK1
  calc 1 - 8 * η / δ ≤ muS p1 R' 𝓚 := hK1
    _ ≤ muS p1 R' (R'.powerset.filter fun H => V0 ∪ H ∈ 𝓕) := by
      apply muS_le_muS hpa hpb
      intro H hH hK
      simp only [h𝓚, Finset.mem_filter] at hK
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hH, hF'sub hK.2⟩

end IC41

end

-- ===== Solutions/IC41C.lean =====
section

set_option autoImplicit false

/-! # Khot–Regev Lemma 4.1 (`k = 2`) from Theorem 2.6, Lemma 2.7, Lemma 2.9 and Theorem 2.3 -/

namespace IC41

open IdentifyControl.KR Finset

variable {N : ℕ}

lemma muP_mono_p (𝓕 : Finset (Finset (Fin N))) (hm : ∀ F ∈ 𝓕, ∀ G, F ⊆ G → G ∈ 𝓕) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) : muP p 𝓕 ≤ muP q 𝓕 := by
  rw [← muS_univ, ← muS_univ]
  exact theorem_2_3_mono _ 𝓕 (fun F hF G _ hFG => hm F hF G hFG) hp hpq hq

/-- the two sides together: disjoint members (end of the proof of Lemma 4.1) -/
theorem cross_core {δ p0 ps p1 p2 η η0 : ℝ} {t0 n0 : ℕ} (hδ : 0 < δ) (hη : η = δ / 32)
    (hp0 : 0 < p0) (hps : ps < 1 / 2)
    (hn0 : ∀ (S : Finset (Fin N)), n0 ≤ S.card → ∀ 𝓗 : Finset (Finset (Fin N)),
      1 / 2 ≤ muS ps S 𝓗 → ∃ H₁ ∈ 𝓗, ∃ H₂ ∈ 𝓗, H₁ ⊆ S ∧ H₂ ⊆ S ∧ Disjoint H₁ H₂)
    (hη0 : η0 * t0 ≤ η * p0 ^ t0) (hη0pos : 0 ≤ η0) (hN : n0 + 2 * t0 ≤ N)
    (𝓕₁ 𝓕₂ 𝓕c₁ 𝓕c₂ : Finset (Finset (Fin N)))
    (hm₁ : ∀ F ∈ 𝓕₁, ∀ G, F ⊆ G → G ∈ 𝓕₁) (hm₂ : ∀ F ∈ 𝓕₂, ∀ G, F ⊆ G → G ∈ 𝓕₂)
    (hμ₁ : δ / 2 ≤ muP p0 𝓕₁) (hμ₂ : δ / 2 ≤ muP p0 𝓕₂)
    (hp1 : p0 < p1) (hp1s : p1 ≤ ps) (hp2 : p0 < p2) (hp2s : p2 ≤ ps)
    (C₁ C₂ J₁ J₂ : Finset (Fin N)) (hC₁ : C₁.card ≤ t0) (hC₂ : C₂.card ≤ t0)
    (hcore₁ : ∀ F G : Finset (Fin N), F ∩ C₁ = G ∩ C₁ → (F ∈ 𝓕c₁ ↔ G ∈ 𝓕c₁))
    (hcore₂ : ∀ F G : Finset (Fin N), F ∩ C₂ = G ∩ C₂ → (F ∈ 𝓕c₂ ↔ G ∈ 𝓕c₂))
    (hsd₁ : muP p1 (symmDiff 𝓕₁ 𝓕c₁) < η) (hsd₂ : muP p2 (symmDiff 𝓕₂ 𝓕c₂) < η)
    (hJ₁ : ∀ j, j ∉ C₁ ∪ J₁ → inflP p1 𝓕₁ j < η0) (hJ₂ : ∀ j, j ∉ C₂ ∪ J₂ → inflP p2 𝓕₂ j < η0)
    (hdisj : Disjoint (C₁ ∪ J₁) (C₂ ∪ J₂)) :
    ∃ G ∈ 𝓕₁, ∃ F ∈ 𝓕₂, Disjoint G F := by
  have hp1pos : 0 < p1 := lt_trans hp0 hp1
  have hp2pos : 0 < p2 := lt_trans hp0 hp2
  have hμ₁' : δ / 2 ≤ muP p1 𝓕₁ := hμ₁.trans (muP_mono_p 𝓕₁ hm₁ hp0.le hp1.le (by linarith))
  have hμ₂' : δ / 2 ≤ muP p2 𝓕₂ := hμ₂.trans (muP_mono_p 𝓕₂ hm₂ hp0.le hp2.le (by linarith))
  have hdC : Disjoint C₁ C₂ := hdisj.mono Finset.subset_union_left Finset.subset_union_left
  have hinf₁ : ∀ j ∈ C₂, inflP p1 𝓕₁ j < η0 := fun j hj =>
    hJ₁ j (fun h => Finset.disjoint_left.1 hdisj h (Finset.mem_union_left _ hj))
  have hinf₂ : ∀ j ∈ C₁, inflP p2 𝓕₂ j < η0 := fun j hj =>
    hJ₂ j (fun h => Finset.disjoint_left.1 hdisj (Finset.mem_union_left _ hj) h)
  obtain ⟨U0, hU0, hb₁⟩ := side hδ hη hp0 hp1 (by linarith) hη0 hη0pos 𝓕₁ 𝓕c₁ hm₁ hμ₁' C₁ hcore₁ hsd₁
    C₂ hC₂ hdC hinf₁
  obtain ⟨V0, hV0, hb₂⟩ := side hδ hη hp0 hp2 (by linarith) hη0 hη0pos 𝓕₂ 𝓕c₂ hm₂ hμ₂' C₂ hcore₂ hsd₂
    C₁ hC₁ hdC.symm hinf₂
  rw [Finset.union_comm C₂ C₁] at hb₂
  set R' := (univ : Finset (Fin N)) \ (C₁ ∪ C₂) with hR'
  set 𝓗₁ := R'.powerset.filter fun H => U0 ∪ H ∈ 𝓕₁ with h𝓗₁
  set 𝓗₂ := R'.powerset.filter fun H => V0 ∪ H ∈ 𝓕₂ with h𝓗₂
  have h8 : 8 * η / δ = 1 / 4 := by rw [hη]; field_simp; ring
  rw [h8] at hb₁ hb₂
  have hmono₁ : ∀ F ∈ 𝓗₁, ∀ G, G ⊆ R' → F ⊆ G → G ∈ 𝓗₁ := by
    intro F hF G hG hFG
    simp only [h𝓗₁, Finset.mem_filter, Finset.mem_powerset] at hF ⊢
    exact ⟨hG, hm₁ _ hF.2 _ (Finset.union_subset_union le_rfl hFG)⟩
  have hmono₂ : ∀ F ∈ 𝓗₂, ∀ G, G ⊆ R' → F ⊆ G → G ∈ 𝓗₂ := by
    intro F hF G hG hFG
    simp only [h𝓗₂, Finset.mem_filter, Finset.mem_powerset] at hF ⊢
    exact ⟨hG, hm₂ _ hF.2 _ (Finset.union_subset_union le_rfl hFG)⟩
  have hps1 : ps ≤ 1 := by linarith
  have hs₁ : 3 / 4 ≤ muS ps R' 𝓗₁ := by
    have := theorem_2_3_mono R' 𝓗₁ hmono₁ hp1pos.le hp1s hps1
    linarith
  have hs₂ : 3 / 4 ≤ muS ps R' 𝓗₂ := by
    have := theorem_2_3_mono R' 𝓗₂ hmono₂ hp2pos.le hp2s hps1
    linarith
  have hsI : 1 / 2 ≤ muS ps R' (𝓗₁ ∩ 𝓗₂) := by
    have := muS_inter_ge (by linarith) hps1 R' 𝓗₁ 𝓗₂
    linarith
  have hcard : n0 ≤ R'.card := by
    rw [hR', Finset.card_univ_diff, Fintype.card_fin]
    have := Finset.card_union_le C₁ C₂
    omega
  obtain ⟨H₁, hH₁, H₂, hH₂, hs1, hs2, hd⟩ := hn0 R' hcard _ hsI
  rw [Finset.mem_inter] at hH₁ hH₂
  have hG : U0 ∪ H₁ ∈ 𝓕₁ := (Finset.mem_filter.1 hH₁.1).2
  have hF : V0 ∪ H₂ ∈ 𝓕₂ := (Finset.mem_filter.1 hH₂.2).2
  refine ⟨_, hG, _, hF, ?_⟩
  have hR1 : ∀ x ∈ R', x ∉ C₁ ∧ x ∉ C₂ := by
    intro x hx
    simp only [hR', Finset.mem_sdiff, Finset.mem_union, not_or] at hx
    exact hx.2
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [Finset.mem_union] at hx hx'
  rcases hx with hx | hx <;> rcases hx' with hx' | hx'
  · exact Finset.disjoint_left.1 hdC (hU0 hx) (hV0 hx')
  · exact (hR1 x (hs2 hx')).1 (hU0 hx)
  · exact (hR1 x (hs1 hx)).2 (hV0 hx')
  · exact Finset.disjoint_left.1 hd hx hx'

/-! ## Transport along a permutation -/

/-- image of a set under a permutation -/
def pm (σ : Equiv.Perm (Fin N)) (F : Finset (Fin N)) : Finset (Fin N) := F.map σ.toEmbedding

lemma pm_inj (σ : Equiv.Perm (Fin N)) : Function.Injective (pm σ) := by
  intro F G h; exact Finset.map_injective _ h

/-- image of a family -/
def pmF (σ : Equiv.Perm (Fin N)) (𝓕 : Finset (Finset (Fin N))) : Finset (Finset (Fin N)) :=
  𝓕.map ⟨pm σ, pm_inj σ⟩

lemma pm_symm (σ : Equiv.Perm (Fin N)) (F : Finset (Fin N)) : pm σ (pm σ.symm F) = F := by
  ext x; simp [pm]

lemma pm_symm' (σ : Equiv.Perm (Fin N)) (F : Finset (Fin N)) : pm σ.symm (pm σ F) = F := by
  ext x; simp [pm]

lemma mem_pmF (σ : Equiv.Perm (Fin N)) (𝓕 : Finset (Finset (Fin N))) (F : Finset (Fin N)) :
    F ∈ pmF σ 𝓕 ↔ pm σ.symm F ∈ 𝓕 := by
  simp only [pmF, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨G, hG, rfl⟩; rwa [pm_symm']
  · intro h; exact ⟨_, h, pm_symm σ F⟩

lemma muP_pmF (p : ℝ) (σ : Equiv.Perm (Fin N)) (𝓕 : Finset (Finset (Fin N))) :
    muP p (pmF σ 𝓕) = muP p 𝓕 := by
  unfold muP pmF
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro F _
  simp [pm]

lemma pmF_mono (σ : Equiv.Perm (Fin N)) (𝓕 : Finset (Finset (Fin N)))
    (hm : ∀ F ∈ 𝓕, ∀ G, F ⊆ G → G ∈ 𝓕) : ∀ F ∈ pmF σ 𝓕, ∀ G, F ⊆ G → G ∈ pmF σ 𝓕 := by
  intro F hF G hFG
  rw [mem_pmF] at hF ⊢
  exact hm _ hF _ (Finset.map_subset_map.2 hFG)

lemma pmF_symmDiff (σ : Equiv.Perm (Fin N)) (𝓐 𝓑 : Finset (Finset (Fin N))) :
    symmDiff (pmF σ 𝓐) (pmF σ 𝓑) = pmF σ (symmDiff 𝓐 𝓑) := by
  ext F
  simp only [Finset.mem_symmDiff, mem_pmF]

lemma pmF_core (σ : Equiv.Perm (Fin N)) (𝓕c : Finset (Finset (Fin N))) (C : Finset (Fin N))
    (hcore : ∀ F G : Finset (Fin N), F ∩ C = G ∩ C → (F ∈ 𝓕c ↔ G ∈ 𝓕c)) :
    ∀ F G : Finset (Fin N), F ∩ pm σ C = G ∩ pm σ C → (F ∈ pmF σ 𝓕c ↔ G ∈ pmF σ 𝓕c) := by
  intro F G h
  rw [mem_pmF, mem_pmF]
  apply hcore
  have e : ∀ H : Finset (Fin N), pm σ.symm H ∩ C = pm σ.symm (H ∩ pm σ C) := by
    intro H
    ext x
    simp only [pm, Finset.mem_inter, Finset.mem_map_equiv, Equiv.symm_symm]
    simp
  rw [e, e, h]

lemma infl_pmF (p : ℝ) (σ : Equiv.Perm (Fin N)) (𝓕 : Finset (Finset (Fin N))) (j : Fin N) :
    inflP p (pmF σ 𝓕) (σ j) = inflP p 𝓕 j := by
  unfold inflP
  rw [← muP_pmF p σ (Finset.univ.filter fun F =>
    xor (decide (insert j F ∈ 𝓕)) (decide (F.erase j ∈ 𝓕)) = true)]
  congr 1
  ext F
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_pmF]
  have h1 : pm σ.symm (insert (σ j) F) = insert j (pm σ.symm F) := by
    ext x; simp [pm, eq_comm, Equiv.symm_apply_eq]
  have h2 : pm σ.symm (F.erase (σ j)) = (pm σ.symm F).erase j := by
    ext x; simp [pm, Equiv.symm_apply_eq]
  rw [h1, h2]

/-! ## Lemma 4.1 -/

theorem lemma_4_1_main (ε δ : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2) (hδ : 0 < δ) :
    ∃ t : ℕ, ∀ N : ℕ, ∃ Lsel : Finset (Finset (Fin N)) → Finset (Fin N),
      (∀ 𝓕 : Finset (Finset (Fin N)), (∀ F ∈ 𝓕, ∀ G, F ⊆ G → G ∈ 𝓕) →
        δ / 2 ≤ muP (1 / 2 - ε) 𝓕 → (Lsel 𝓕).card ≤ t) ∧
      ∀ 𝓕₁ 𝓕₂ : Finset (Finset (Fin N)), (∀ F ∈ 𝓕₁, ∀ G, F ⊆ G → G ∈ 𝓕₁) →
        (∀ F ∈ 𝓕₂, ∀ G, F ⊆ G → G ∈ 𝓕₂) →
        δ / 2 ≤ muP (1 / 2 - ε) 𝓕₁ → δ / 2 ≤ muP (1 / 2 - ε) 𝓕₂ →
        ∀ π : Equiv.Perm (Fin N), (∀ G ∈ 𝓕₁, ∀ F ∈ 𝓕₂, ∃ a ∈ G, π a ∈ F) →
          ∃ a ∈ Lsel 𝓕₁, π a ∈ Lsel 𝓕₂ := by
  set p0 : ℝ := 1 / 2 - ε with hp0d
  set ps : ℝ := 1 / 2 - ε / 2 with hpsd
  set η : ℝ := δ / 32 with hηd
  have hp0 : 0 < p0 := by rw [hp0d]; linarith
  have hps : ps < 1 / 2 := by rw [hpsd]; linarith
  have hηpos : 0 < η := by rw [hηd]; positivity
  obtain ⟨t0, h26⟩ := theorem_2_6 p0 (ε / 2) η hp0 (by positivity) (by rw [hp0d]; linarith) hηpos
  obtain ⟨n0, h29⟩ := lemma_2_9_two (ε / 2) (by positivity) (by linarith)
  set η0 : ℝ := η * p0 ^ t0 / (t0 + 1) with hη0d
  have hη0pos : 0 < η0 := by rw [hη0d]; positivity
  have hη0 : η0 * t0 ≤ η * p0 ^ t0 := by
    rw [hη0d, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : 0 ≤ η * p0 ^ t0 := by positivity
    nlinarith
  refine ⟨t0 + ⌈(2 / ε) / η0⌉₊ + (n0 + 2 * t0), fun N => ?_⟩
  -- the data of Theorem 2.6, chosen for every family
  have h26' : ∀ 𝓕 : Finset (Finset (Fin N)), ∃ (p' : ℝ) (C : Finset (Fin N))
      (𝓕c : Finset (Finset (Fin N))), (∀ F ∈ 𝓕, ∀ G, F ⊆ G → G ∈ 𝓕) →
        p0 < p' ∧ p' < p0 + ε / 2 ∧ C.card ≤ t0 ∧
        (∀ F G : Finset (Fin N), F ∩ C = G ∩ C → (F ∈ 𝓕c ↔ G ∈ 𝓕c)) ∧
        ∑ i, inflP p' 𝓕 i ≤ 1 / (ε / 2) ∧ muP p' (symmDiff 𝓕 𝓕c) < η := by
    intro 𝓕
    by_cases hm : ∀ F ∈ 𝓕, ∀ G, F ⊆ G → G ∈ 𝓕
    · obtain ⟨p', C, 𝓕c, h⟩ := h26 N 𝓕 hm
      exact ⟨p', C, 𝓕c, fun _ => h⟩
    · exact ⟨0, ∅, ∅, fun h => absurd h hm⟩
  choose pf Cf Ff hf using h26'
  set Jf : Finset (Finset (Fin N)) → Finset (Fin N) := fun 𝓕 =>
    Finset.univ.filter fun j => j ∉ Cf 𝓕 ∧ η0 ≤ inflP (pf 𝓕) 𝓕 j with hJf
  classical
  refine ⟨fun 𝓕 => if N < n0 + 2 * t0 then Finset.univ else Cf 𝓕 ∪ Jf 𝓕, ?_, ?_⟩
  · intro 𝓕 hm _
    simp only
    split_ifs with hN
    · rw [Finset.card_univ, Fintype.card_fin]; omega
    · obtain ⟨hpa, hpb, hC, -, hsum, -⟩ := hf 𝓕 hm
      have hp'0 : 0 ≤ pf 𝓕 := by linarith
      have hp'1 : pf 𝓕 ≤ 1 := by rw [hp0d] at hpb; linarith
      have hinfnn : ∀ j, 0 ≤ inflP (pf 𝓕) 𝓕 j := by
        intro j; unfold inflP; rw [← muS_univ]; exact muS_nonneg hp'0 hp'1 _ _
      have hJ : ((Jf 𝓕).card : ℝ) * η0 ≤ 2 / ε := by
        calc ((Jf 𝓕).card : ℝ) * η0 = ∑ j ∈ Jf 𝓕, η0 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ j ∈ Jf 𝓕, inflP (pf 𝓕) 𝓕 j := by
            apply Finset.sum_le_sum
            intro j hj
            simp only [hJf, Finset.mem_filter] at hj
            exact hj.2.2
          _ ≤ ∑ j, inflP (pf 𝓕) 𝓕 j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hinfnn j)
          _ ≤ 1 / (ε / 2) := hsum
          _ = 2 / ε := by field_simp
      have hJc : (Jf 𝓕).card ≤ ⌈(2 / ε) / η0⌉₊ := by
        have : ((Jf 𝓕).card : ℝ) ≤ (2 / ε) / η0 := by rw [le_div_iff₀ hη0pos]; exact hJ
        exact_mod_cast this.trans (Nat.le_ceil _)
      have := Finset.card_union_le (Cf 𝓕) (Jf 𝓕)
      omega
  · intro 𝓕₁ 𝓕₂ hm₁ hm₂ hμ₁ hμ₂ π hcross
    simp only
    split_ifs with hN
    · obtain ⟨G, hG⟩ : 𝓕₁.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [h] at hμ₁; simp [muP] at hμ₁; linarith
      obtain ⟨F, hF⟩ : 𝓕₂.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [h] at hμ₂; simp [muP] at hμ₂; linarith
      obtain ⟨a, -, -⟩ := hcross G hG F hF
      exact ⟨a, Finset.mem_univ _, Finset.mem_univ _⟩
    · push Not at hN
      by_contra hcon
      push Not at hcon
      obtain ⟨hp1a, hp1b, hC₁, hcore₁, -, hsd₁⟩ := hf 𝓕₁ hm₁
      obtain ⟨hp2a, hp2b, hC₂, hcore₂, -, hsd₂⟩ := hf 𝓕₂ hm₂
      set σ := π.symm with hσ
      have hps0 : p0 + ε / 2 = ps := by rw [hp0d, hpsd]; ring
      have hcc := cross_core (N := N) (δ := δ) (p0 := p0) (ps := ps) (p1 := pf 𝓕₁) (p2 := pf 𝓕₂)
        (η := η) (η0 := η0) (t0 := t0) (n0 := n0) hδ hηd hp0 hps
        (fun S hS 𝓗 h => h29 S hS 𝓗 (by rw [hpsd] at h; convert h using 2))
        hη0 hη0pos.le hN 𝓕₁ (pmF σ 𝓕₂) (Ff 𝓕₁) (pmF σ (Ff 𝓕₂)) hm₁ (pmF_mono σ 𝓕₂ hm₂)
        hμ₁ (by rw [muP_pmF]; exact hμ₂) hp1a (by linarith) hp2a (by linarith)
        (Cf 𝓕₁) (pm σ (Cf 𝓕₂)) (Jf 𝓕₁) (pm σ (Jf 𝓕₂)) hC₁ (by simp [pm]; exact hC₂)
        hcore₁ (pmF_core σ _ _ hcore₂) hsd₁ (by rw [pmF_symmDiff, muP_pmF]; exact hsd₂)
        ?_ ?_ ?_
      · obtain ⟨G, hG, F', hF', hd⟩ := hcc
        rw [mem_pmF] at hF'
        obtain ⟨a, ha, haF⟩ := hcross G hG _ hF'
        apply Finset.disjoint_left.1 hd ha
        simp only [pm, Finset.mem_map_equiv, hσ, Equiv.symm_symm] at haF
        simpa using haF
      · intro j hj
        simp only [hJf, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
          not_and, not_le] at hj
        by_cases hc : j ∈ Cf 𝓕₁
        · exact absurd hc hj.1
        · exact hj.2 hc
      · intro j hj
        have hj' : π j ∉ Cf 𝓕₂ ∪ Jf 𝓕₂ := by
          intro h
          apply hj
          rcases Finset.mem_union.1 h with h | h
          · exact Finset.mem_union_left _ (by simp [pm, hσ, h])
          · exact Finset.mem_union_right _ (by simp [pm, hσ, h])
        have e : j = σ (π j) := by simp [hσ]
        rw [e, infl_pmF]
        simp only [hJf, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
          not_and, not_le] at hj'
        exact hj'.2 hj'.1
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        have hx2' : π x ∈ Cf 𝓕₂ ∪ Jf 𝓕₂ := by
          rcases Finset.mem_union.1 hx2 with h | h
          · simp only [pm, Finset.mem_map_equiv, hσ, Equiv.symm_symm] at h
            exact Finset.mem_union_left _ h
          · simp only [pm, Finset.mem_map_equiv, hσ, Equiv.symm_symm] at h
            exact Finset.mem_union_right _ h
        exact hcon x hx1 hx2'

end IC41

end

open IdentifyControl.KR

theorem solution (ε δ : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2) (hδ : 0 < δ) :
    ∃ t : ℕ, ∀ N : ℕ, ∃ Lsel : Finset (Finset (Fin N)) → Finset (Fin N),
      (∀ 𝓕 : Finset (Finset (Fin N)), (∀ F ∈ 𝓕, ∀ G, F ⊆ G → G ∈ 𝓕) →
        δ / 2 ≤ muP (1 / 2 - ε) 𝓕 → (Lsel 𝓕).card ≤ t) ∧
      ∀ 𝓕₁ 𝓕₂ : Finset (Finset (Fin N)), (∀ F ∈ 𝓕₁, ∀ G, F ⊆ G → G ∈ 𝓕₁) →
        (∀ F ∈ 𝓕₂, ∀ G, F ⊆ G → G ∈ 𝓕₂) →
        δ / 2 ≤ muP (1 / 2 - ε) 𝓕₁ → δ / 2 ≤ muP (1 / 2 - ε) 𝓕₂ →
        ∀ π : Equiv.Perm (Fin N), (∀ G ∈ 𝓕₁, ∀ F ∈ 𝓕₂, ∃ a ∈ G, π a ∈ F) →
          ∃ a ∈ Lsel 𝓕₁, π a ∈ Lsel 𝓕₂ :=
  IC41.lemma_4_1_main ε δ hε hε2 hδ

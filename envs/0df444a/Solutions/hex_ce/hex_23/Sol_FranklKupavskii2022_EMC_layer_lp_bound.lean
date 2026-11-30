-- Prove2me | solution 1 for FranklKupavskii2022.EMC.layer_lp_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:04:23.033202+00:00
-- url     : https://prove2.me/submissions/5a292926-fbcf-421b-904e-677f450dd31e

import Mathlib
import Definitions.hex_04.hex_dc.Def_FranklKupavskii2022_EMC_matchingNumber
import Definitions.hex_4a.hex_47.Def_FranklKupavskii2022_EMC_IsInitial
import Definitions.hex_be.hex_91.Def_FranklKupavskii2022_EMC_resShadow
import Definitions.hex_0c.hex_5d.Def_FranklKupavskii2022_EMC_layerLP
import Theorems.hex_a2.hex_75.Thm_FranklKupavskii2022_EMC_shadow_dense_prefix
import Theorems.hex_d0.hex_43.Thm_FranklKupavskii2022_EMC_restricted_shadow_layer

open FinsetFamily FranklKupavskii2022.EMC

theorem LP_iF_range (s k : ℕ) (F : Finset ℕ) (i : ℕ) (hi1 : 1 ≤ i) (hik : i < k)
    (hi : i + 1 ≤ (F ∩ Finset.Icc 1 (i * (s + 1) - 1)).card) :
    1 ≤ iF s k F ∧ iF s k F < k := by
  unfold iF
  have hmem : i ∈ (Finset.Ico 1 k).filter
      (fun j => j + 1 ≤ (F ∩ Finset.Icc 1 (j * (s + 1) - 1)).card) := by
    simp only [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨hi1, hik⟩, hi⟩
  constructor
  · exact le_trans hi1 (Finset.le_sup (f := id) hmem)
  · have hne : ((Finset.Ico 1 k).filter
        (fun j => j + 1 ≤ (F ∩ Finset.Icc 1 (j * (s + 1) - 1)).card)).Nonempty := ⟨i, hmem⟩
    obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup _ hne id
    rw [hjeq]
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    exact hj.1.2

theorem LP_layer_facts (m s k i : ℕ) (F : Finset ℕ) (hF : F ⊆ Finset.Icc 1 m) (hFk : F.card = k)
    (hi1 : 1 ≤ i) (hik : i < k) (hiF : iF s k F = i) :
    (F ∩ Finset.Icc 1 (i * (s + 1) - 1)).card = i + 1 ∧
      F \ Finset.Icc 1 (i * (s + 1) - 1) ⊆ Finset.Icc ((i + 1) * (s + 1)) m := by
  set S := (Finset.Ico 1 k).filter
      (fun j => j + 1 ≤ (F ∩ Finset.Icc 1 (j * (s + 1) - 1)).card) with hS
  have hsup : S.sup id = i := hiF
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sup_empty] at hsup
    simp at hsup; omega
  obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup _ hne id
  have hji : j = i := by rw [← hsup, hjeq]; rfl
  subst hji
  have hj' := hj
  simp only [hS, Finset.mem_filter, Finset.mem_Ico] at hj'
  have hge := hj'.2
  set A := Finset.Icc 1 (j * (s + 1) - 1) with hA
  rcases Nat.lt_or_ge (j + 1) k with hlt | hge2
  · -- j + 1 < k
    have hnot : j + 1 ∉ S := by
      intro h
      have := Finset.le_sup (f := id) h
      rw [hsup] at this; simp at this
    simp only [hS, Finset.mem_filter, Finset.mem_Ico, not_and, not_le] at hnot
    have hlt2 := hnot ⟨by omega, hlt⟩
    set A' := Finset.Icc 1 ((j + 1) * (s + 1) - 1) with hA'
    have hAA' : A ⊆ A' := by
      intro x hx; simp only [hA, hA', Finset.mem_Icc] at hx ⊢
      constructor
      · exact hx.1
      · have : j * (s + 1) ≤ (j + 1) * (s + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
    have hsub : F ∩ A ⊆ F ∩ A' := Finset.inter_subset_inter_left hAA'
    have hc1 := Finset.card_le_card hsub
    have heq : F ∩ A = F ∩ A' := Finset.eq_of_subset_of_card_le hsub (by omega)
    refine ⟨by omega, ?_⟩
    intro x hx
    rw [Finset.mem_sdiff] at hx
    have hxA' : x ∉ A' := by
      intro h
      have : x ∈ F ∩ A' := Finset.mem_inter.mpr ⟨hx.1, h⟩
      rw [← heq] at this
      exact hx.2 (Finset.mem_inter.mp this).2
    have hxm := hF hx.1
    simp only [hA', Finset.mem_Icc, not_and, not_le] at hxA' hxm ⊢
    have hpos : 1 ≤ (j + 1) * (s + 1) := Nat.mul_pos (by omega) (by omega)
    have := hxA' hxm.1
    omega
  · -- j + 1 = k
    have hjk : j + 1 = k := by omega
    have hle : (F ∩ A).card ≤ F.card := Finset.card_le_card Finset.inter_subset_left
    have hFA : F ∩ A = F := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    refine ⟨by rw [hFA]; omega, ?_⟩
    intro x hx
    rw [Finset.mem_sdiff] at hx
    exfalso; apply hx.2
    rw [← hFA] at hx
    exact (Finset.mem_inter.mp hx.1).2

theorem LP_layer_card (m s k i : ℕ) (G : Finset (Finset ℕ))
    (hG : G ⊆ (Finset.Icc 1 m).powersetCard k) (hi1 : 1 ≤ i) (hik : i < k) :
    (layer s k G i).card ≤ layerBound m s k i := by
  set A := Finset.Icc 1 (i * (s + 1) - 1) with hA
  set B := Finset.Icc ((i + 1) * (s + 1)) m with hB
  have hcA : A.card = i * (s + 1) - 1 := by rw [hA, Nat.card_Icc]; omega
  have hcB : B.card = m + 1 - (i + 1) * (s + 1) := by rw [hB, Nat.card_Icc]
  have hmaps : ∀ F ∈ layer s k G i, (F ∩ A, F \ A) ∈ (A.powersetCard (i + 1)) ×ˢ (B.powersetCard (k - i - 1)) := by
    intro F hF
    unfold layer at hF
    rw [Finset.mem_filter] at hF
    have hFG := hG hF.1
    rw [Finset.mem_powersetCard] at hFG
    obtain ⟨h1, h2⟩ := LP_layer_facts m s k i F hFG.1 hFG.2 hi1 hik hF.2
    rw [← hA] at h1 h2
    rw [← hB] at h2
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
    refine ⟨⟨Finset.inter_subset_right, h1⟩, ⟨h2, ?_⟩⟩
    show (F \ A).card = k - i - 1
    have := Finset.card_sdiff_add_card_inter F A
    have hk2 := hFG.2
    omega
  have hinj : Set.InjOn (fun F : Finset ℕ => (F ∩ A, F \ A)) (layer s k G i : Set (Finset ℕ)) := by
    intro F₁ _ F₂ _ h
    simp only [Prod.mk.injEq] at h
    rw [← Finset.sdiff_union_inter F₁ A, ← Finset.sdiff_union_inter F₂ A, h.1, h.2]
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hcA, hcB] at this
  unfold layerBound
  exact this

theorem solution (m k s : ℕ) (hk : 2 ≤ k) (hs : 1 ≤ s) (G : Finset (Finset ℕ))
    (hG : G ⊆ (Finset.Icc 1 m).powersetCard k) (hinit : IsInitial m k G)
    (hν : matchingNumber (∂ G) ≤ s) (μ : ℝ) (hμ : 0 ≤ μ) :
    (G.card : ℝ) ≤ μ * s * ((∂ G).card : ℝ) +
      ∑ i ∈ Finset.Ico 1 k, max 0 (1 - μ * ((i : ℝ) + 1) / i) * (layerBound m s k i : ℝ) := by
  have hcor := shadow_dense_prefix m k s hk hs G hG hinit hν
  obtain ⟨h8a, h8b⟩ := restricted_shadow_layer m k s hk hs G hG hinit hν
  -- G.card = Σ layer cards
  have hrange : ∀ F ∈ G, iF s k F ∈ Finset.Ico 1 k := by
    intro F hF
    obtain ⟨i, hi1, hik, hi⟩ := hcor F hF
    obtain ⟨a, b⟩ := LP_iF_range s k F i hi1 hik hi
    exact Finset.mem_Ico.mpr ⟨a, b⟩
  have hcard : G.card = ∑ i ∈ Finset.Ico 1 k, (layer s k G i).card := by
    unfold layer
    exact Finset.card_eq_sum_card_fiberwise hrange
  -- restricted shadows
  have hdisj : (Finset.Ico 1 k : Set ℕ).PairwiseDisjoint (fun i => resShadow s k (layer s k G i)) := by
    intro i hi j hj hij
    simp only [Finset.coe_Ico, Set.mem_Ico] at hi hj
    exact h8b i j hi.1 hi.2 hj.1 hj.2 hij
  have hsub : (Finset.Ico 1 k).biUnion (fun i => resShadow s k (layer s k G i)) ⊆ ∂ G := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨i, _, hx⟩ := hx
    unfold resShadow at hx
    rw [Finset.mem_filter] at hx
    have hmono : ∂ (layer s k G i) ⊆ ∂ G := Finset.shadow_monotone (Finset.filter_subset _ _)
    exact hmono hx.1
  have hres : ∑ i ∈ Finset.Ico 1 k, ((resShadow s k (layer s k G i)).card : ℝ) ≤ ((∂ G).card : ℝ) := by
    have := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj] at this
    exact_mod_cast this
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hterm : ∀ i ∈ Finset.Ico 1 k, ((layer s k G i).card : ℝ) ≤
      max 0 (1 - μ * ((i : ℝ) + 1) / i) * (layerBound m s k i : ℝ) +
        μ * s * ((resShadow s k (layer s k G i)).card : ℝ) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hiR : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    set a := ((layer s k G i).card : ℝ) with ha
    have ha0 : 0 ≤ a := by positivity
    have hU : a ≤ (layerBound m s k i : ℝ) := by rw [ha]; exact_mod_cast LP_layer_card m s k i G hG hi.1 hi.2
    have h8 := h8a i hi.1 hi.2
    have e1 : a = (1 - μ * ((i : ℝ) + 1) / i) * a + μ * s * (((i : ℝ) + 1) / (i * s) * a) := by
      field_simp; ring
    have e2 : (1 - μ * ((i : ℝ) + 1) / i) * a ≤ max 0 (1 - μ * ((i : ℝ) + 1) / i) * (layerBound m s k i : ℝ) := by
      calc (1 - μ * ((i : ℝ) + 1) / i) * a ≤ max 0 (1 - μ * ((i : ℝ) + 1) / i) * a :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) ha0
        _ ≤ _ := mul_le_mul_of_nonneg_left hU (le_max_left _ _)
    have e3 : μ * s * (((i : ℝ) + 1) / (i * s) * a) ≤ μ * s * ((resShadow s k (layer s k G i)).card : ℝ) :=
      mul_le_mul_of_nonneg_left h8 (by positivity)
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hG' : (G.card : ℝ) = ∑ i ∈ Finset.Ico 1 k, ((layer s k G i).card : ℝ) := by
    rw [hcard]; push_cast; rfl
  have hfin : μ * s * ∑ i ∈ Finset.Ico 1 k, ((resShadow s k (layer s k G i)).card : ℝ) ≤
      μ * s * ((∂ G).card : ℝ) := mul_le_mul_of_nonneg_left hres (by positivity)
  linarith

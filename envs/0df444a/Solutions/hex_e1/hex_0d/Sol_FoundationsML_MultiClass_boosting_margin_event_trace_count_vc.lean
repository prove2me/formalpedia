-- Prove2me | solution 1 for FoundationsML.MultiClass.boosting_margin_event_trace_count_vc
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:28:30.19814+00:00
-- url     : https://prove2.me/submissions/b6ba4137-05de-459b-b920-b02d2fc56447

import Mathlib
import Definitions.hex_a8.hex_bb.Def_FoundationsML_RademacherVC_HasVCDim
import Theorems.hex_5a.hex_74.Thm_FoundationsML_RademacherVC_sauer_lemma
import Theorems.hex_d9.hex_c3.Thm_FoundationsML_MultiClass_haussler_long_cover_size_bound

open FoundationsML.RademacherVC FoundationsML.MultiClass

open Finset in
theorem solution {X : Type*} (H : Set (X → Bool)) (d m N : ℕ)
    (hH : HasVCDim H d) (hd : 1 ≤ d) (hdm : d ≤ m) (hN : 0 < N)
    (x : Fin m → X) (y : Fin m → Bool) :
    (Nat.card {t : Fin m → Bool // ∃ h ∈ H, t = h ∘ x} : ℝ) ≤ (Real.exp 1 * m / d) ^ d ∧
    ((Set.range (fun v : Fin N → H => fun i => (if y i then 1 else -1 : ℝ) *
        ((1 / (N : ℝ)) * ∑ k, (if (v k : X → Bool) (x i) then 1 else -1)))).ncard : ℝ) ≤
      (Real.exp 1 * m / d) ^ (d * N) ∧
    ∃ 𝒜 : Finset (Finset (Fin m)), (𝒜.card : ℝ) ≤ (N + 1) * (Real.exp 1 * m / d) ^ (d * N) ∧
      ∀ (v : Fin N → H) (θ : ℝ), 0 < θ →
        univ.filter (fun i => θ / 2 < (if y i then 1 else -1 : ℝ) *
          ((1 / (N : ℝ)) * ∑ k, (if (v k : X → Bool) (x i) then 1 else -1))) ∈ 𝒜 := by
  classical
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hB0 : (0 : ℝ) ≤ Real.exp 1 * m / d := by positivity
  -- the finite set of traces of H on x
  set T : Finset (Fin m → Bool) := univ.filter (fun t => ∃ h ∈ H, t = h ∘ x) with hT
  have hTcard : (T.card : ℝ) ≤ (Real.exp 1 * m / d) ^ d := by
    have h1 : T.card = Nat.card {t : Fin m → Bool // ∃ h ∈ H, t = h ∘ x} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h2 : Nat.card {t : Fin m → Bool // ∃ h ∈ H, t = h ∘ x} ≤ GrowthFunction H m := by
      unfold GrowthFunction
      refine le_ciSup (f := fun x : Fin m → X => Nat.card {t : Fin m → Bool // ∃ h ∈ H, t = h ∘ x})
        ⟨2 ^ m, ?_⟩ x
      rintro _ ⟨z, rfl⟩
      calc Nat.card {t : Fin m → Bool // ∃ h ∈ H, t = h ∘ z} ≤ Nat.card (Fin m → Bool) := by
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
            exact Fintype.card_subtype_le _
        _ = 2 ^ m := by simp
    have h3 := sauer_lemma H d hH m
    have h4 := haussler_long_cover_size_bound m d hd hdm 1 one_pos le_rfl
    simp only [div_one, one_pow, mul_one, one_mul] at h4
    rw [h1]
    calc (Nat.card {t : Fin m → Bool // ∃ h ∈ H, t = h ∘ x} : ℝ)
        ≤ ((∑ i ∈ range (d + 1), m.choose i : ℕ) : ℝ) := by exact_mod_cast h2.trans h3
      _ = ∑ i ∈ range (d + 1), (m.choose i : ℝ) := by push_cast; rfl
      _ ≤ _ := h4
  have hTN : ((T.card ^ N : ℕ) : ℝ) ≤ (Real.exp 1 * m / d) ^ (d * N) := by
    push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hTcard N
  set G : (Fin N → (Fin m → Bool)) → Fin m → ℝ := fun τ i => (if y i then 1 else -1 : ℝ) *
    ((1 / (N : ℝ)) * ∑ k, (if τ k i then 1 else -1)) with hG
  have hmemT : ∀ v : Fin N → H, (fun k => (v k : X → Bool) ∘ x) ∈ Fintype.piFinset fun _ => T := by
    intro v
    exact Fintype.mem_piFinset.2 fun k => mem_filter.2 ⟨mem_univ _, (v k : X → Bool), (v k).2, rfl⟩
  have hcardpi : (Fintype.piFinset fun _ : Fin N => T).card = T.card ^ N := by
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have : T.card = (univ.filter (fun t => ∃ h ∈ H, t = h ∘ x)).card := rfl
    rw [← this]; exact hTcard
  · have hsub : Set.range (fun v : Fin N → H => fun i => (if y i then 1 else -1 : ℝ) *
        ((1 / (N : ℝ)) * ∑ k, (if (v k : X → Bool) (x i) then 1 else -1))) ⊆
        ((Fintype.piFinset fun _ : Fin N => T).image G : Set (Fin m → ℝ)) := by
      rintro _ ⟨v, rfl⟩
      exact mem_coe.2 (mem_image.2 ⟨_, hmemT v, rfl⟩)
    have := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at this
    calc _ ≤ (((Fintype.piFinset fun _ : Fin N => T).image G).card : ℝ) := by exact_mod_cast this
      _ ≤ (T.card ^ N : ℕ) := by exact_mod_cast hcardpi ▸ card_image_le
      _ ≤ _ := hTN
  · refine ⟨((Fintype.piFinset fun _ : Fin N => T) ×ˢ range (N + 1)).image
      (fun p => univ.filter (fun i => ((p.2 : ℕ) : ℝ) + 1 ≤ N * G p.1 i)), ?_, ?_⟩
    · have hc : (((Fintype.piFinset fun _ : Fin N => T) ×ˢ range (N + 1)).image
          (fun p => univ.filter (fun i => ((p.2 : ℕ) : ℝ) + 1 ≤ N * G p.1 i))).card ≤
          T.card ^ N * (N + 1) := by
        refine card_image_le.trans ?_
        rw [card_product, hcardpi, card_range]
      calc _ ≤ ((T.card ^ N * (N + 1) : ℕ) : ℝ) := by exact_mod_cast hc
        _ = (N + 1) * ((T.card ^ N : ℕ) : ℝ) := by push_cast; ring
        _ ≤ _ := by gcongr
    · intro v θ hθ
      set τ : Fin N → (Fin m → Bool) := fun k => (v k : X → Bool) ∘ x with hτ
      -- integrality of N * G
      have hint : ∀ i, ∃ z : ℤ, (N : ℝ) * G τ i = z ∧ (z : ℝ) ≤ N := by
        intro i
        set n := (univ.filter fun k => τ k i = true).card with hn
        have hnN : n ≤ N := (card_filter_le _ _).trans (by simp)
        have hsum : ∑ k, (if τ k i then (1 : ℝ) else -1) = 2 * n - N := by
          have : ∀ k, (if τ k i then (1 : ℝ) else -1) = 2 * (if τ k i = true then 1 else 0) - 1 := by
            intro k; cases τ k i <;> norm_num
          rw [sum_congr rfl fun k _ => this k, sum_sub_distrib, ← mul_sum, sum_boole]
          simp [hn]
        have hnR : (n : ℝ) ≤ N := by exact_mod_cast hnN
        by_cases hy : y i
        · refine ⟨2 * n - N, ?_, ?_⟩
          · simp only [hG, hy, if_true, hsum]; push_cast; field_simp
          · push_cast; linarith
        · refine ⟨N - 2 * n, ?_, ?_⟩
          · simp only [hG, hy, hsum]; push_cast; field_simp; ring
          · push_cast; have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; linarith
      set a := (N : ℝ) * θ / 2 with ha
      have ha0 : 0 ≤ a := by positivity
      refine mem_image.2 ⟨(τ, min ⌊a⌋₊ N), mem_product.2 ⟨hmemT v, ?_⟩, ?_⟩
      · exact mem_range.2 (Nat.lt_succ_of_le (min_le_right _ _))
      · ext i
        simp only [mem_filter, mem_univ, true_and]
        change ((min ⌊a⌋₊ N : ℕ) : ℝ) + 1 ≤ N * G τ i ↔ θ / 2 < G τ i
        obtain ⟨z, hz, hzN⟩ := hint i
        rw [hz]
        have hlt : θ / 2 < G τ i ↔ a < z := by
          rw [← hz, ha]
          constructor
          · intro h1; nlinarith
          · intro h1; nlinarith
        rw [hlt]
        constructor
        · intro h1
          have hc : min ⌊a⌋₊ N < N := by
            have : ((min ⌊a⌋₊ N : ℕ) : ℝ) < N := by linarith
            exact_mod_cast this
          have hcf : min ⌊a⌋₊ N = ⌊a⌋₊ := by
            rcases le_total ⌊a⌋₊ N with h2 | h2
            · exact min_eq_left h2
            · rw [min_eq_right h2] at hc; exact absurd hc (lt_irrefl _)
          rw [hcf] at h1
          exact lt_of_lt_of_le (Nat.lt_floor_add_one a) h1
        · intro h1
          have h2 : ((⌊a⌋₊ : ℕ) : ℝ) < z := lt_of_le_of_lt (Nat.floor_le ha0) h1
          have h3 : ((⌊a⌋₊ : ℕ) : ℤ) < z := by exact_mod_cast h2
          have h4 : ((⌊a⌋₊ : ℕ) : ℤ) + 1 ≤ z := h3
          have h5 : (((⌊a⌋₊ : ℕ) : ℝ)) + 1 ≤ z := by exact_mod_cast h4
          have h6 : ((min ⌊a⌋₊ N : ℕ) : ℝ) ≤ ((⌊a⌋₊ : ℕ) : ℝ) := by
            exact_mod_cast min_le_left _ _
          linarith

-- Prove2me | solution 1 for RecoveryStorage3SUM.Adaptive.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:08:02.028893+00:00
-- url     : https://prove2.me/submissions/7f274f92-dee2-4719-bcc6-cb2e3afe2468

import Mathlib
import Definitions.hex_f6.hex_e2.Def_RecoveryStorage3SUM_Adaptive_Protocol
import Definitions.hex_20.hex_f8.Def_RecoveryStorage3SUM_Adaptive_Laws
import Theorems.hex_b2.hex_3f.Thm_RecoveryStorage3SUM_Adaptive_clean_prob
import Theorems.hex_fb.hex_a8.Thm_RecoveryStorage3SUM_Adaptive_pass_rate
import Theorems.hex_50.hex_7d.Thm_RecoveryStorage3SUM_Adaptive_binom_tail

set_option autoImplicit false

namespace RS3_U44
open RecoveryStorage3SUM.Adaptive
open Classical

lemma unifProb_nonneg {α : Type*} (S : Finset α) (E : α → Prop) : 0 ≤ unifProb S E := by
  unfold unifProb; positivity

lemma unifProb_mono {α : Type*} (S : Finset α) (E F : α → Prop) (h : ∀ x ∈ S, E x → F x) :
    unifProb S E ≤ unifProb S F := by
  unfold unifProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, h x hx.1 hx.2⟩)

lemma unifProb_union {α ι : Type*} (S : Finset α) (T : Finset ι) (E : ι → α → Prop) :
    unifProb S (fun x => ∃ i ∈ T, E i x) ≤ ∑ i ∈ T, unifProb S (E i) := by
  unfold unifProb
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card (t := T.biUnion (fun i => S.filter (E i))) ?_)) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_biUnion] at hx ⊢
    obtain ⟨hxS, i, hi, he⟩ := hx
    exact ⟨i, hi, hxS, he⟩
  · exact_mod_cast Finset.card_biUnion_le

lemma unifProb_sub {α : Type*} (S T : Finset α) (hST : S ⊆ T) (E : α → Prop) (c : ℝ)
    (hT : (T.card : ℝ) ≤ c * S.card) (hS : S.Nonempty) : unifProb S E ≤ c * unifProb T E := by
  unfold unifProb
  have hSpos : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hTpos : (0:ℝ) < T.card := by exact_mod_cast (hS.mono hST).card_pos
  have h1 : ((S.filter E).card : ℝ) ≤ (T.filter E).card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hST)
  have h0 : (0:ℝ) ≤ ((T.filter E).card : ℝ) / T.card := by positivity
  rw [div_le_iff₀ hSpos]
  calc ((S.filter E).card : ℝ) ≤ (T.filter E).card := h1
    _ = ((T.filter E).card / T.card) * T.card := by field_simp
    _ ≤ ((T.filter E).card / T.card) * (c * S.card) := mul_le_mul_of_nonneg_left hT h0
    _ = c * ((T.filter E).card / T.card) * S.card := by ring

lemma unifProb_prod_fst {α β : Type*} (s : Finset α) (t : Finset β) (P : α → Prop)
    (ht : t.Nonempty) : unifProb (s ×ˢ t) (fun x => P x.1) = unifProb s P := by
  unfold unifProb
  have hc : ((s ×ˢ t).filter fun x => P x.1).card = (s.filter P).card * t.card := by
    rw [← Finset.card_product]; congr 1; ext x; simp [and_assoc, and_comm, and_left_comm]
  rw [hc, Finset.card_product]
  have : (0:ℝ) < t.card := by exact_mod_cast ht.card_pos
  push_cast
  rw [mul_div_mul_right _ _ this.ne']

/-- Probability that an accepted attempt is not clean for `c`. -/
lemma accepted_notclean (H κ : ℕ) (δ : ℝ) (cK : ℕ) (C : ℝ) (A B R : Finset ℤ) (c : ℤ)
    (hne : (passingAttempts A B R δ (logCount cK A.card) (numParts A.card δ)).Nonempty)
    (hcard : ((attemptSpace A δ (logCount cK A.card) (numParts A.card δ)).card : ℝ) ≤
        2 * ((passingAttempts A B R δ (logCount cK A.card) (numParts A.card δ)).card : ℝ))
    (hcl : unifProb (primeSpace A.card δ) (fun p => ¬ CleanFor B R p c) ≤ C) :
    unifProb (passingAttempts A B R δ (logCount cK A.card) (numParts A.card δ))
      (fun x => ¬ CleanFor B R x.1 c) ≤ 2 * C := by
  have hsub : passingAttempts A B R δ (logCount cK A.card) (numParts A.card δ) ⊆
      attemptSpace A δ (logCount cK A.card) (numParts A.card δ) := by
    unfold passingAttempts; exact Finset.filter_subset _ _
  have h1 := unifProb_sub _ _ hsub (fun x => ¬ CleanFor B R x.1 c) 2 hcard hne
  have htne : (partitionsSpace A (logCount cK A.card) (numParts A.card δ)).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    have hx' := hsub hx
    unfold attemptSpace at hx'
    exact ⟨x.2, (Finset.mem_product.1 hx').2⟩
  have h2 : unifProb (attemptSpace A δ (logCount cK A.card) (numParts A.card δ))
      (fun x => ¬ CleanFor B R x.1 c) = unifProb (primeSpace A.card δ) (fun p => ¬ CleanFor B R p c) := by
    unfold attemptSpace
    exact unifProb_prod_fst _ _ (fun p => ¬ CleanFor B R p c) htne
  rw [h2] at h1
  linarith

lemma exists_large (C D : ℝ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    1 ≤ Real.log n ∧ 8 * C / Real.log n ^ 2 ≤ Real.exp (-(2 * D)) := by
  set K₀ : ℝ := max 1 (8 * C * Real.exp (2 * D)) with hK₀
  refine ⟨⌈Real.exp K₀⌉₊, fun n hn => ?_⟩
  have hn' : Real.exp K₀ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
  have hlog : K₀ ≤ Real.log n := by
    have := Real.log_le_log (Real.exp_pos K₀) hn'
    rwa [Real.log_exp] at this
  have h1 : 1 ≤ Real.log n := le_trans (le_max_left _ _) hlog
  refine ⟨h1, ?_⟩
  have hl2 : Real.log n ≤ Real.log n ^ 2 := by nlinarith
  have hpos : 0 < Real.log n ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  have hE : 8 * C ≤ Real.exp (-(2 * D)) * Real.log n := by
    have h3 : 8 * C * Real.exp (2 * D) ≤ Real.log n := le_trans (le_max_right _ _) hlog
    have h4 : Real.exp (-(2 * D)) * Real.exp (2 * D) = 1 := by
      rw [← Real.exp_add]; simp
    have h5 : 0 < Real.exp (-(2 * D)) := Real.exp_pos _
    calc 8 * C = 8 * C * Real.exp (2 * D) * Real.exp (-(2 * D)) := by
          rw [mul_assoc (8 * C), mul_comm (Real.exp (2 * D)), h4, mul_one]
      _ ≤ Real.log n * Real.exp (-(2 * D)) := mul_le_mul_of_nonneg_right h3 h5.le
      _ = Real.exp (-(2 * D)) * Real.log n := by ring
  calc 8 * C ≤ Real.exp (-(2 * D)) * Real.log n := hE
    _ ≤ Real.exp (-(2 * D)) * Real.log n ^ 2 :=
        mul_le_mul_of_nonneg_left hl2 (Real.exp_pos _).le

/-- `x^k ≤ n^{-D}` when `x ≤ exp(-2D)` and `2k ≥ log n`. -/
lemma pow_le_rpow (x D : ℝ) (k n : ℕ) (hx0 : 0 ≤ x) (hx : x ≤ Real.exp (-(2 * D))) (hD : 0 ≤ D)
    (hn : 1 ≤ n) (hk : Real.log n ≤ 2 * k) : x ^ k ≤ (n : ℝ) ^ (-D) := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_def_of_pos hnpos]
  calc x ^ k ≤ Real.exp (-(2 * D)) ^ k := pow_le_pow_left₀ hx0 hx k
    _ = Real.exp (-(2 * D) * k) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (Real.log n * -D) := by
        apply Real.exp_le_exp.2
        nlinarith

theorem main (H κ : ℕ) (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (d : ℝ) (hd : 0 < d)
    (cJ cK : ℕ) (hcJ : 1 ≤ cJ) (hcK : 1 ≤ cK) :
    ∃ n₀ : ℕ, ∀ A B R : Finset ℤ, n₀ ≤ A.card → B.card = A.card →
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      R ∈ sampleSpace A δ → HeavyCovered A B R δ →
      unifProb (acceptedRuns A B R δ (logCount cJ A.card) (logCount cK A.card) (numParts A.card δ))
        (fun runs => ¬ ∀ c : ℤ, PolyBounded H κ A.card c →
          logCount cJ A.card ≤ 2 * (Finset.univ.filter fun j => CleanFor B R (runs j).1 c).card) ≤
        (A.card : ℝ) ^ (-d) := by
  obtain ⟨C, n₁, hC, hclean⟩ := clean_prob H κ δ hδ₀ hδ₁
  obtain ⟨n₂, hpass⟩ := pass_rate H κ δ hδ₀ hδ₁ cK hcK
  set D : ℝ := d + κ + 2 with hD
  obtain ⟨n₃, hlarge⟩ := exists_large C D
  refine ⟨max (max n₁ n₂) (max n₃ (3 * H * 2 ^ κ + 3)), ?_⟩
  intro A B R hn hB hAb hBb hR hcov
  set n := A.card with hndef
  have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : n₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : 3 * H * 2 ^ κ + 3 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  obtain ⟨hlog1, hsmall⟩ := hlarge n hn3
  obtain ⟨hne, hcard⟩ := hpass A B R hn2 hB hAb hBb hR hcov
  set J := logCount cJ n with hJ
  set k := J - J / 2 with hk
  set S := passingAttempts A B R δ (logCount cK n) (numParts n δ) with hS
  set M : ℤ := (H : ℤ) * ((n : ℤ) + 2) ^ κ with hM
  set T : Finset ℤ := Finset.Icc (-M) M with hT
  -- reduce the event to a union over T
  have hev : ∀ runs ∈ acceptedRuns A B R δ J (logCount cK n) (numParts n δ),
      (¬ ∀ c : ℤ, PolyBounded H κ n c →
          J ≤ 2 * (Finset.univ.filter fun j => CleanFor B R (runs j).1 c).card) →
      ∃ c ∈ T, k ≤ (Finset.univ.filter fun j => ¬ CleanFor B R (runs j).1 c).card := by
    intro runs _ h
    push Not at h
    obtain ⟨c, hc, hlt⟩ := h
    refine ⟨c, ?_, ?_⟩
    · unfold PolyBounded at hc
      rw [hT, Finset.mem_Icc]
      constructor <;> [linarith [neg_abs_le c]; linarith [le_abs_self c]]
    · have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin J))) (fun j => CleanFor B R (runs j).1 c)
      simp only [Finset.card_univ, Fintype.card_fin] at hsum
      omega
  have hstep1 := unifProb_mono _ _ _ hev
  have hstep2 := unifProb_union (acceptedRuns A B R δ J (logCount cK n) (numParts n δ)) T
    (fun c runs => k ≤ (Finset.univ.filter fun j => ¬ CleanFor B R (runs j).1 c).card)
  -- each term
  have hJlog : Real.log n ≤ J := by
    have h1 : Real.log n ≤ (cJ : ℝ) * Real.log n := by
      have : (1:ℝ) ≤ cJ := by exact_mod_cast hcJ
      nlinarith
    exact le_trans h1 (Nat.le_ceil _)
  have h2k : J ≤ 2 * k := by omega
  have hnpos1 : 1 ≤ n := by omega
  have hterm : ∀ c ∈ T, unifProb (acceptedRuns A B R δ J (logCount cK n) (numParts n δ))
      (fun runs => k ≤ (Finset.univ.filter fun j => ¬ CleanFor B R (runs j).1 c).card) ≤
      (n : ℝ) ^ (-D) := by
    intro c hc
    have hcb : PolyBounded H κ n c := by
      unfold PolyBounded
      rw [hT, Finset.mem_Icc] at hc
      exact abs_le.2 ⟨by linarith [hc.1], hc.2⟩
    have hq := accepted_notclean H κ δ cK _ A B R c hne hcard
      (hclean A B R c hn1 hB hAb hBb hcb hR)
    rw [← hndef] at hq
    set q := unifProb S (fun x => ¬ CleanFor B R x.1 c) with hqdef
    have hq0 : 0 ≤ q := unifProb_nonneg _ _
    have hbt := binom_tail S (fun x => ¬ CleanFor B R x.1 c) J k
    have hacc : acceptedRuns A B R δ J (logCount cK n) (numParts n δ) =
        Fintype.piFinset fun _ : Fin J => S := rfl
    rw [hacc]
    refine le_trans (le_of_eq ?_) (le_trans hbt ?_)
    · unfold unifProb; congr; funext x; congr 2; ext j; simp only [Finset.mem_filter]
    have hch : (J.choose k : ℝ) ≤ 4 ^ k := by
      have h1 : J.choose k ≤ 2 ^ J := Nat.choose_le_two_pow J k
      have h2 : 2 ^ J ≤ 4 ^ k := by
        calc 2 ^ J ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) h2k
          _ = 4 ^ k := by rw [pow_mul]; norm_num
      exact_mod_cast le_trans h1 h2
    have h4q : 4 * q ≤ Real.exp (-(2 * D)) := by
      have : 4 * q ≤ 8 * C / Real.log n ^ 2 := by
        have : 4 * q ≤ 4 * (2 * (C / Real.log n ^ 2)) := by linarith
        linarith [show 4 * (2 * (C / Real.log n ^ 2)) = 8 * C / Real.log n ^ 2 by ring]
      linarith
    calc (J.choose k : ℝ) * q ^ k ≤ 4 ^ k * q ^ k := mul_le_mul_of_nonneg_right hch (pow_nonneg hq0 _)
      _ = (4 * q) ^ k := by rw [mul_pow]
      _ ≤ (n : ℝ) ^ (-D) := pow_le_rpow (4 * q) D k n (by positivity) h4q (by positivity) hnpos1
          (by have : (J:ℝ) ≤ 2 * k := by exact_mod_cast h2k
              linarith)
  have hsum : ∑ c ∈ T, unifProb (acceptedRuns A B R δ J (logCount cK n) (numParts n δ))
      (fun runs => k ≤ (Finset.univ.filter fun j => ¬ CleanFor B R (runs j).1 c).card) ≤
      (T.card : ℝ) * (n : ℝ) ^ (-D) := by
    have := Finset.sum_le_sum hterm
    simpa using this
  -- bound T.card
  have hTcard : (T.card : ℝ) ≤ (n : ℝ) ^ ((κ : ℝ) + 1) := by
    have hTc : T.card = (2 * M + 1).toNat := by
      rw [hT, Int.card_Icc]; congr 1; ring
    have hM0 : 0 ≤ M := by positivity
    have hTc' : (T.card : ℝ) = 2 * (H : ℝ) * ((n : ℝ) + 2) ^ κ + 1 := by
      rw [hTc]
      have : ((2 * M + 1).toNat : ℤ) = 2 * M + 1 := Int.toNat_of_nonneg (by linarith)
      have h' : (((2 * M + 1).toNat : ℕ) : ℝ) = ((2 * M + 1 : ℤ) : ℝ) := by
        exact_mod_cast this
      rw [h', hM]; push_cast; ring
    rw [hTc', Real.rpow_add (by positivity), Real.rpow_one, Real.rpow_natCast]
    have hn2' : ((n : ℝ) + 2) ≤ 2 * n := by
      have : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      linarith
    have hpow : ((n : ℝ) + 2) ^ κ ≤ (2:ℝ) ^ κ * (n : ℝ) ^ κ := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hn2' κ
    have hn4' : 3 * (H : ℝ) * 2 ^ κ + 3 ≤ n := by exact_mod_cast hn4
    have hnk : (1:ℝ) ≤ (n : ℝ) ^ κ := one_le_pow₀ (by exact_mod_cast hnpos1)
    have h2k0 : (0:ℝ) ≤ 2 ^ κ := by positivity
    have hH0 : (0:ℝ) ≤ H := by positivity
    calc 2 * (H : ℝ) * ((n : ℝ) + 2) ^ κ + 1 ≤ 2 * (H : ℝ) * ((2:ℝ) ^ κ * (n : ℝ) ^ κ) + 1 := by
          gcongr
      _ ≤ (3 * (H : ℝ) * 2 ^ κ + 3) * (n : ℝ) ^ κ := by nlinarith [mul_nonneg hH0 h2k0]
      _ ≤ (n : ℝ) ^ κ * n := by nlinarith
  have hnpos : (0:ℝ) < n := by exact_mod_cast hnpos1
  have hfinal : (T.card : ℝ) * (n : ℝ) ^ (-D) ≤ (n : ℝ) ^ (-d) := by
    calc (T.card : ℝ) * (n : ℝ) ^ (-D) ≤ (n : ℝ) ^ ((κ : ℝ) + 1) * (n : ℝ) ^ (-D) :=
          mul_le_mul_of_nonneg_right hTcard (by positivity)
      _ = (n : ℝ) ^ ((κ : ℝ) + 1 + -D) := by rw [← Real.rpow_add hnpos]
      _ ≤ (n : ℝ) ^ (-d) := by
          apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hnpos1)
          rw [hD]; linarith
  calc _ ≤ _ := hstep1
    _ ≤ _ := hstep2
    _ ≤ _ := hsum
    _ ≤ _ := hfinal

end RS3_U44

open RecoveryStorage3SUM.Adaptive in
open Classical in
theorem solution (H κ : ℕ) (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (d : ℝ) (hd : 0 < d)
    (cJ cK : ℕ) (hcJ : 1 ≤ cJ) (hcK : 1 ≤ cK) :
    ∃ n₀ : ℕ, ∀ A B R : Finset ℤ, n₀ ≤ A.card → B.card = A.card →
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      R ∈ sampleSpace A δ → HeavyCovered A B R δ →
      unifProb (acceptedRuns A B R δ (logCount cJ A.card) (logCount cK A.card) (numParts A.card δ))
        (fun runs => ¬ ∀ c : ℤ, PolyBounded H κ A.card c →
          logCount cJ A.card ≤ 2 * (Finset.univ.filter fun j => CleanFor B R (runs j).1 c).card) ≤
        (A.card : ℝ) ^ (-d) := by
  exact RS3_U44.main H κ δ hδ₀ hδ₁ d hd cJ cK hcJ hcK

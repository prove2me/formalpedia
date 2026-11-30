-- Prove2me | solution 1 for RecoveryStorage3SUM.Adaptive.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:07:06.098836+00:00
-- url     : https://prove2.me/submissions/c51042b3-b092-4975-a89e-b32078422feb

import Mathlib
import Definitions.hex_20.hex_f8.Def_RecoveryStorage3SUM_Adaptive_Laws

set_option autoImplicit false

namespace RS3_S_lemma41
open RecoveryStorage3SUM.Adaptive

/-- `C(m, s) (m+w)^s ≤ C(m+w, s) m^s`. -/
lemma choose_mul_pow_le (m w : ℕ) : ∀ s : ℕ,
    ((m.choose s : ℝ) * ((m + w : ℕ) : ℝ) ^ s ≤ ((m + w).choose s : ℝ) * (m : ℝ) ^ s)
  | 0 => by simp
  | s + 1 => by
    have IH := choose_mul_pow_le m w s
    by_cases hs : s + 1 ≤ m
    · have h1 : ((m.choose (s + 1) : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) =
          (m.choose s : ℝ) * ((m : ℝ) - s) := by
        have := Nat.choose_succ_right_eq m s
        have h' : ((m.choose (s+1) * (s+1) : ℕ) : ℝ) = ((m.choose s * (m - s) : ℕ) : ℝ) := by
          rw [this]
        push_cast [Nat.cast_sub (by omega : s ≤ m)] at h'
        push_cast
        linarith
      have h2 : (((m + w).choose (s + 1) : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) =
          ((m + w).choose s : ℝ) * (((m + w : ℕ) : ℝ) - s) := by
        have := Nat.choose_succ_right_eq (m + w) s
        have h' : (((m + w).choose (s+1) * (s+1) : ℕ) : ℝ) =
            (((m + w).choose s * (m + w - s) : ℕ) : ℝ) := by rw [this]
        push_cast [Nat.cast_sub (by omega : s ≤ m + w)] at h'
        push_cast
        linarith
      have hspos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
      have hm : (s : ℝ) + 1 ≤ m := by exact_mod_cast hs
      have hmw : ((m + w : ℕ) : ℝ) = (m : ℝ) + w := by push_cast; ring
      rw [← mul_le_mul_iff_left₀ hspos]
      calc (m.choose (s + 1) : ℝ) * ((m + w : ℕ) : ℝ) ^ (s + 1) * ((s + 1 : ℕ) : ℝ)
          = ((m.choose (s + 1) : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) * ((m + w : ℕ) : ℝ) ^ (s + 1) := by
            ring
        _ = (m.choose s : ℝ) * ((m : ℝ) - s) * ((m + w : ℕ) : ℝ) ^ (s + 1) := by rw [h1]
        _ = ((m.choose s : ℝ) * ((m + w : ℕ) : ℝ) ^ s) * (((m : ℝ) - s) * ((m + w : ℕ) : ℝ)) := by
            ring
        _ ≤ (((m + w).choose s : ℝ) * (m : ℝ) ^ s) * (((m : ℝ) - s) * ((m + w : ℕ) : ℝ)) := by
            apply mul_le_mul_of_nonneg_right IH
            apply mul_nonneg (by linarith) (by positivity)
        _ ≤ (((m + w).choose s : ℝ) * (m : ℝ) ^ s) * ((((m + w : ℕ) : ℝ) - s) * m) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [hmw]
            have : (0 : ℝ) ≤ s * w := by positivity
            nlinarith
        _ = (((m + w).choose (s + 1) : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) * (m : ℝ) ^ (s + 1) := by
            rw [h2]; ring
        _ = ((m + w).choose (s + 1) : ℝ) * (m : ℝ) ^ (s + 1) * ((s + 1 : ℕ) : ℝ) := by ring
    · have : m.choose (s + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [this]; simp only [Nat.cast_zero, zero_mul]; positivity

/-- `C(n-w, s) ≤ C(n, s) exp(-w s / n)`. -/
lemma choose_avoid (n w s : ℕ) (hw : w ≤ n) (hn : 0 < n) :
    (((n - w).choose s : ℕ) : ℝ) ≤ (n.choose s : ℝ) * Real.exp (-(w : ℝ) * s / n) := by
  have h := choose_mul_pow_le (n - w) w s
  rw [show n - w + w = n by omega] at h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnw : ((n - w : ℕ) : ℝ) = n - w := by push_cast [Nat.cast_sub hw]; ring
  rw [hnw] at h
  have hratio : (((n:ℝ) - w) / n) ^ s ≤ Real.exp (-(w : ℝ) * s / n) := by
    have hb : ((n:ℝ) - w) / n ≤ Real.exp (-(w:ℝ) / n) := by
      have := Real.add_one_le_exp (-(w:ℝ) / n)
      have e : ((n:ℝ) - w) / n = -(w:ℝ)/n + 1 := by field_simp; ring
      rw [e]; exact this
    have h0 : 0 ≤ ((n:ℝ) - w) / n := by
      apply div_nonneg _ hn'.le
      have : (w:ℝ) ≤ n := by exact_mod_cast hw
      linarith
    calc (((n:ℝ) - w) / n) ^ s ≤ (Real.exp (-(w:ℝ) / n)) ^ s := pow_le_pow_left₀ h0 hb s
      _ = Real.exp (-(w : ℝ) * s / n) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
  have hpow : (0 : ℝ) < (n : ℝ) ^ s := by positivity
  calc (((n - w).choose s : ℕ) : ℝ) = (((n - w).choose s : ℕ) : ℝ) * (n:ℝ) ^ s / (n:ℝ) ^ s := by
        field_simp
    _ ≤ (n.choose s : ℝ) * ((n:ℝ) - w) ^ s / (n:ℝ) ^ s := by
        apply div_le_div_of_nonneg_right h hpow.le
    _ = (n.choose s : ℝ) * ((((n:ℝ) - w) / n) ^ s) := by rw [div_pow]; ring
    _ ≤ (n.choose s : ℝ) * Real.exp (-(w : ℝ) * s / n) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)

theorem main (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (d : ℝ) (hd : 0 < d) :
    ∃ n₀ : ℕ, ∀ A B : Finset ℤ, n₀ ≤ A.card → B.card = A.card →
      unifProb (sampleSpace A δ) (fun R => ¬ HeavyCovered A B R δ) ≤ (A.card : ℝ) ^ (-d) := by
  classical
  refine ⟨⌈Real.exp ((2 + d) / 3)⌉₊ + 1, ?_⟩
  intro A B hn hB
  set n := A.card with hndef
  set s := sampleSize n δ with hsdef
  have hnpos : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hlog : (2 + d) / 3 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn']
    have := Nat.le_ceil (Real.exp ((2 + d) / 3))
    have h2 : ((⌈Real.exp ((2 + d) / 3)⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : _ ≤ n)
    linarith
  have hlog0 : 0 ≤ Real.log n := by linarith
  have hsn : s ≤ n := min_le_right _ _
  -- heavy values
  set S := (A ×ˢ B).image (fun x : ℤ × ℤ => x.1 + x.2) with hSdef
  set Hv := S.filter (fun c => IsHeavy A B δ c) with hHv
  set Wc : ℤ → Finset ℤ := fun c => A.filter (fun a => c - a ∉ B) with hWc
  have hsub : (sampleSpace A δ).filter (fun R => ¬ HeavyCovered A B R δ) ⊆
      Hv.biUnion (fun c => (Wc c).powersetCard s) := by
    intro R hR
    simp only [Finset.mem_filter, sampleSpace, Finset.mem_powersetCard] at hR
    obtain ⟨⟨hRA, hRs⟩, hnot⟩ := hR
    unfold HeavyCovered at hnot
    push Not at hnot
    obtain ⟨c, hc, hcm⟩ := hnot
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard]
    refine ⟨c, ?_, ?_, hRs⟩
    · simp only [hHv, Finset.mem_filter, hSdef, Finset.mem_image]
      refine ⟨?_, hc⟩
      have := hc.1
      unfold countIn at this
      obtain ⟨x, hx⟩ := Finset.card_pos.mp this
      simp only [Finset.mem_filter] at hx
      exact ⟨x, hx.1, hx.2⟩
    · intro a ha
      simp only [hWc, Finset.mem_filter]
      refine ⟨hRA ha, fun hb => hcm ?_⟩
      unfold markedSet
      simp only [Finset.mem_image, Finset.mem_product]
      exact ⟨(a, c - a), ⟨ha, hb⟩, by ring⟩
  -- each term
  have hterm : ∀ c ∈ Hv, (((Wc c).powersetCard s).card : ℝ) ≤
      (n.choose s : ℝ) * Real.exp (-3 * Real.log n ^ 2) := by
    intro c hc
    simp only [hHv, Finset.mem_filter] at hc
    obtain ⟨_, hpos, hheavy⟩ := hc
    rw [Finset.card_powersetCard]
    set w := countIn A B c
    have hwA : w ≤ (A.filter fun a => c - a ∈ B).card := by
      apply Finset.card_le_card_of_injOn (fun x : ℤ × ℤ => x.1)
      · intro x hx
        simp only [Finset.coe_filter, Finset.mem_product] at hx
        simp only [Finset.coe_filter, Set.mem_ofPred_eq]
        refine ⟨hx.1.1, ?_⟩
        have : c - x.1 = x.2 := by rw [← hx.2]; ring
        rw [this]; exact hx.1.2
      · intro x hx y hy hxy
        simp only [Finset.coe_filter, Finset.mem_product] at hx hy
        simp only at hxy
        ext
        · exact hxy
        · have := hx.2; have := hy.2; omega
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := A) (fun a => c - a ∈ B)
    have hWcard : (Wc c).card ≤ n - w := by
      simp only [hWc]; omega
    have hwn : w ≤ n := by omega
    by_cases hsn' : s = n
    · have h0 : (Wc c).card.choose s = 0 := Nat.choose_eq_zero_of_lt (by have : 1 ≤ w := hpos; omega)
      rw [h0]; simp only [Nat.cast_zero]; positivity
    calc (((Wc c).card.choose s : ℕ) : ℝ) ≤ (((n - w).choose s : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_le_choose s hWcard
      _ ≤ (n.choose s : ℝ) * Real.exp (-(w : ℝ) * s / n) := choose_avoid n w s hwn hnpos
      _ ≤ (n.choose s : ℝ) * Real.exp (-3 * Real.log n ^ 2) := by
          · apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.exp_le_exp.mpr
            have hs3 : 3 * (n : ℝ) ^ (1 - δ) ≤ s := by
              have : s = ⌈3 * (n : ℝ) ^ (1 - δ)⌉₊ := by
                simp only [hsdef, sampleSize] at hsn' ⊢
                rcases min_choice ⌈3 * (n : ℝ) ^ (1 - δ)⌉₊ n with h | h
                · exact h
                · exact absurd h hsn'
              rw [this]; exact Nat.le_ceil _
            have hwτ : (n : ℝ) ^ δ * Real.log n ^ 2 ≤ w := hheavy
            have hprod : (n : ℝ) ^ (1 - δ) * (n : ℝ) ^ δ = n := by
              rw [← Real.rpow_add hn']; simp
            have h1 : 3 * Real.log n ^ 2 * n ≤ (w : ℝ) * s := by
              have e : 3 * Real.log n ^ 2 * n =
                  (3 * (n : ℝ) ^ (1 - δ)) * ((n : ℝ) ^ δ * Real.log n ^ 2) := by
                rw [show (3 * (n : ℝ) ^ (1 - δ)) * ((n : ℝ) ^ δ * Real.log n ^ 2) =
                  3 * Real.log n ^ 2 * ((n : ℝ) ^ (1 - δ) * (n : ℝ) ^ δ) by ring, hprod]
              rw [e, mul_comm (w : ℝ)]
              apply mul_le_mul hs3 hwτ (by positivity) (by positivity)
            have : 3 * Real.log n ^ 2 ≤ (w : ℝ) * s / n := by
              rw [le_div_iff₀ hn']; linarith
            have e2 : -(w : ℝ) * s / n = -((w : ℝ) * s / n) := by ring
            rw [e2]; linarith
  have hHv_card : (Hv.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : Hv.card ≤ S.card := Finset.card_filter_le _ _
    have h2 : S.card ≤ (A ×ˢ B).card := Finset.card_image_le
    rw [Finset.card_product, hB] at h2
    have hAn : A.card = n := rfl
    rw [hAn] at h2
    have : Hv.card ≤ n ^ 2 := by rw [sq]; omega
    exact_mod_cast this
  have hchoose : (0 : ℝ) < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hsn
  have hcard : (((sampleSpace A δ).filter (fun R => ¬ HeavyCovered A B R δ)).card : ℝ) ≤
      (n : ℝ) ^ 2 * ((n.choose s : ℝ) * Real.exp (-3 * Real.log n ^ 2)) := by
    calc (((sampleSpace A δ).filter (fun R => ¬ HeavyCovered A B R δ)).card : ℝ)
        ≤ ((Hv.biUnion (fun c => (Wc c).powersetCard s)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ c ∈ Hv, (((Wc c).powersetCard s).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ c ∈ Hv, (n.choose s : ℝ) * Real.exp (-3 * Real.log n ^ 2) :=
          Finset.sum_le_sum hterm
      _ = Hv.card * ((n.choose s : ℝ) * Real.exp (-3 * Real.log n ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ 2 * ((n.choose s : ℝ) * Real.exp (-3 * Real.log n ^ 2)) :=
          mul_le_mul_of_nonneg_right hHv_card (by positivity)
  have hss : ((sampleSpace A δ).card : ℝ) = n.choose s := by
    simp only [sampleSpace, Finset.card_powersetCard]; rfl
  unfold unifProb
  rw [hss, div_le_iff₀ hchoose]
  have hfin : (n : ℝ) ^ 2 * Real.exp (-3 * Real.log n ^ 2) ≤ (n : ℝ) ^ (-d) := by
    rw [Real.rpow_def_of_pos hn']
    have e : (n : ℝ) ^ 2 = Real.exp (2 * Real.log n) := by
      rw [← Real.exp_log (by positivity : (0:ℝ) < (n:ℝ)^2), Real.log_pow]; norm_num
    rw [e, ← Real.exp_add, Real.exp_le_exp]
    nlinarith
  have hfinal : (n : ℝ) ^ 2 * ((n.choose s : ℝ) * Real.exp (-3 * Real.log n ^ 2)) ≤
      (n : ℝ) ^ (-d) * n.choose s := by
    calc (n : ℝ) ^ 2 * ((n.choose s : ℝ) * Real.exp (-3 * Real.log n ^ 2))
        = ((n : ℝ) ^ 2 * Real.exp (-3 * Real.log n ^ 2)) * n.choose s := by ring
      _ ≤ (n : ℝ) ^ (-d) * n.choose s := mul_le_mul_of_nonneg_right hfin hchoose.le
  have hc2 := le_trans hcard hfinal
  refine le_trans (le_of_eq ?_) hc2
  congr 2
  ext R
  simp

end RS3_S_lemma41

open RecoveryStorage3SUM.Adaptive in
theorem solution (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (d : ℝ) (hd : 0 < d) :
    ∃ n₀ : ℕ, ∀ A B : Finset ℤ, n₀ ≤ A.card → B.card = A.card →
      unifProb (sampleSpace A δ) (fun R => ¬ HeavyCovered A B R δ) ≤ (A.card : ℝ) ^ (-d) :=
  RS3_S_lemma41.main δ hδ₀ hδ₁ d hd

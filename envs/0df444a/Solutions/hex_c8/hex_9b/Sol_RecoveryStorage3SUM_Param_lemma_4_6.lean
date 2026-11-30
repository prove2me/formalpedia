-- Prove2me | solution 1 for RecoveryStorage3SUM.Param.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:42:48.582848+00:00
-- url     : https://prove2.me/submissions/ab50207a-ecba-48a7-a2ff-85f86d4cac9f

import Mathlib
import Definitions.hex_d1.hex_46.Def_RecoveryStorage3SUM_Param
import Theorems.hex_a3.hex_f1.Thm_RecoveryStorage3SUM_Adaptive_lemma_2_2

set_option autoImplicit false

namespace RS3_PB_lemma_4_6
open RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param

lemma unifProb_mono {α : Type*} (S : Finset α) (E F : α → Prop) (h : ∀ x ∈ S, E x → F x) :
    unifProb S E ≤ unifProb S F := by
  classical
  unfold unifProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, h x hx.1 hx.2⟩)

lemma markov {α : Type*} (S : Finset α) (f : α → ℝ) (t : ℝ) (ht : 0 < t)
    (hf : ∀ x, 0 ≤ f x) :
    unifProb S (fun x => t < f x) ≤ (∑ x ∈ S, f x) / (t * S.card) := by
  classical
  unfold unifProb
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · simp [h0]
  have hS : (0 : ℝ) < S.card := by exact_mod_cast hpos
  rw [div_le_div_iff₀ hS (by positivity)]
  have h1 : t * ((S.filter fun x => t < f x).card : ℝ) ≤ ∑ x ∈ S, f x := by
    calc t * ((S.filter fun x => t < f x).card : ℝ)
        = ∑ x ∈ S.filter (fun x => t < f x), t := by rw [Finset.sum_const]; ring
      _ ≤ ∑ x ∈ S.filter (fun x => t < f x), f x :=
          Finset.sum_le_sum fun x hx => (Finset.mem_filter.1 hx).2.le
      _ ≤ ∑ x ∈ S, f x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun x _ _ => hf x)
  calc ((S.filter fun x => t < f x).card : ℝ) * (t * S.card)
      = (t * ((S.filter fun x => t < f x).card : ℝ)) * S.card := by ring
    _ ≤ (∑ x ∈ S, f x) * S.card := by gcongr


lemma dvd_of_residue_eq (p : ℕ) (hp : 0 < p) (u v : ℤ) (h : residue p u = residue p v) :
    (p : ℤ) ∣ u - v := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  unfold residue at h
  have h1 : 0 ≤ u % (p : ℤ) := Int.emod_nonneg _ hp'.ne'
  have h2 : 0 ≤ v % (p : ℤ) := Int.emod_nonneg _ hp'.ne'
  have h3 : u % (p : ℤ) = v % (p : ℤ) := by
    have := congrArg (fun n : ℕ => (n : ℤ)) h
    simpa only [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] using this
  have : v ≡ u [ZMOD p] := h3.symm
  exact this.dvd

def S2 (A B : Finset ℤ) (c : ℤ) (p : ℕ) : Finset (ℤ × ℤ) :=
  ((A ×ˢ B).filter fun x => x.1 + x.2 ≠ c).filter fun x => (p : ℤ) ∣ x.1 + x.2 - c

lemma card_M_le (A B R : Finset ℤ) (τ : ℕ) (c : ℤ) (p : ℕ) (hp : 0 < p)
    (hcov : HeavyCoveredP A B R τ) :
    (unmarkedClass A B R p (residue p c)).card ≤ τ + (S2 A B c p).card := by
  classical
  set S1 := (A ×ˢ B).filter fun x => x.1 + x.2 = c ∧ x.1 + x.2 ∉ markedSet R B with hS1
  have hsub : unmarkedClass A B R p (residue p c) ⊆ S1 ∪ S2 A B c p := by
    intro x hx
    simp only [unmarkedClass, Finset.mem_filter] at hx
    by_cases hxc : x.1 + x.2 = c
    · exact Finset.mem_union_left _ (by simp only [hS1, Finset.mem_filter]; exact ⟨hx.1, hxc, hx.2.2⟩)
    · apply Finset.mem_union_right
      simp only [S2, Finset.mem_filter]
      exact ⟨⟨hx.1, hxc⟩, dvd_of_residue_eq p hp _ _ hx.2.1⟩
  have hS1c : S1.card ≤ τ := by
    rcases S1.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · simp [h]
    · have hx' := hx
      simp only [hS1, Finset.mem_filter] at hx'
      obtain ⟨hxAB, hxc, hxm⟩ := hx'
      have hle : S1.card ≤ countIn A B c := by
        unfold countIn
        exact Finset.card_le_card (fun y hy => by
          simp only [hS1, Finset.mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.1⟩)
      have hpos : 0 < countIn A B c := lt_of_lt_of_le (Finset.card_pos.2 ⟨x, hx⟩) hle
      have hnh : ¬ IsHeavyP A B τ c := fun hh => by
        have := hcov c hh
        rw [← hxc] at this
        exact hxm this
      have hlt : countIn A B c < τ := by
        by_contra hge
        exact hnh ⟨hpos, le_of_not_gt hge⟩
      omega
  calc (unmarkedClass A B R p (residue p c)).card ≤ (S1 ∪ S2 A B c p).card :=
        Finset.card_le_card hsub
    _ ≤ S1.card + (S2 A B c p).card := Finset.card_union_le _ _
    _ ≤ _ := by omega

lemma sum_S2 (A B : Finset ℤ) (c : ℤ) (PS : Finset ℕ) :
    ∑ p ∈ PS, ((S2 A B c p).card : ℝ) =
      ∑ x ∈ (A ×ˢ B).filter (fun x => x.1 + x.2 ≠ c),
        ((PS.filter fun p : ℕ => (p : ℤ) ∣ x.1 + x.2 - c).card : ℝ) := by
  classical
  simp only [S2, Finset.card_filter, Nat.cast_sum]
  rw [Finset.sum_comm]

lemma card_filter_le_of_unifProb {α : Type*} (S : Finset α) (E : α → Prop) [DecidablePred E]
    (b : ℝ) (hb : unifProb S E ≤ b) (hb0 : 0 ≤ b) :
    ((S.filter E).card : ℝ) ≤ b * S.card := by
  classical
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [Finset.card_eq_zero.1 h0]; simp
  have hS : (0 : ℝ) < S.card := by exact_mod_cast hpos
  unfold unifProb at hb
  rw [div_le_iff₀ hS] at hb
  refine le_of_eq_of_le ?_ hb
  congr 2
  ext x; simp

lemma fresh_bound (A B R : Finset ℤ) (τ : ℕ) (c : ℤ) (PS : Finset ℕ) (hcov : HeavyCoveredP A B R τ)
    (b : ℝ) (hb0 : 0 ≤ b) (hτ1 : 1 ≤ τ)
    (hdiv : ∀ x ∈ A ×ˢ B, x.1 + x.2 ≠ c →
      unifProb PS (fun p : ℕ => (p : ℤ) ∣ x.1 + x.2 - c) ≤ b)
    (hPS : ∀ p ∈ PS, 0 < p) :
    unifProb PS (fun p => 2 * τ < (unmarkedClass A B R p (residue p c)).card) ≤
      (A.card * B.card : ℝ) * b / τ := by
  classical
  have hτ : (0 : ℝ) < τ := by exact_mod_cast hτ1
  calc unifProb PS (fun p => 2 * τ < (unmarkedClass A B R p (residue p c)).card)
      ≤ unifProb PS (fun p => (τ : ℝ) < ((S2 A B c p).card : ℝ)) := by
        apply unifProb_mono
        intro p hp h
        have := card_M_le A B R τ c p (hPS p hp) hcov
        have h2 : τ < (S2 A B c p).card := by omega
        exact_mod_cast h2
    _ ≤ (∑ p ∈ PS, ((S2 A B c p).card : ℝ)) / (τ * PS.card) :=
        markov PS _ τ hτ (fun _ => Nat.cast_nonneg _)
    _ ≤ (A.card * B.card : ℝ) * b / τ := by
        rcases Nat.eq_zero_or_pos PS.card with h0 | hpos
        · rw [h0]; simp only [Nat.cast_zero, mul_zero, div_zero]
          exact div_nonneg (mul_nonneg (by positivity) hb0) hτ.le
        have hS : (0 : ℝ) < PS.card := by exact_mod_cast hpos
        rw [sum_S2, div_le_div_iff₀ (by positivity) hτ]
        have hsum : ∑ x ∈ (A ×ˢ B).filter (fun x => x.1 + x.2 ≠ c),
            ((PS.filter fun p : ℕ => (p : ℤ) ∣ x.1 + x.2 - c).card : ℝ) ≤
            ((A ×ˢ B).filter (fun x => x.1 + x.2 ≠ c)).card * (b * PS.card) := by
          calc _ ≤ ∑ x ∈ (A ×ˢ B).filter (fun x => x.1 + x.2 ≠ c), (b * PS.card) := by
                apply Finset.sum_le_sum
                intro x hx
                simp only [Finset.mem_filter] at hx
                exact card_filter_le_of_unifProb _ _ b (hdiv x hx.1 hx.2) hb0
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : (((A ×ˢ B).filter (fun x => x.1 + x.2 ≠ c)).card : ℝ) ≤ A.card * B.card := by
          have := Finset.card_le_card (Finset.filter_subset (fun x : ℤ × ℤ => x.1 + x.2 ≠ c) (A ×ˢ B))
          rw [Finset.card_product] at this
          exact_mod_cast this
        calc (∑ x ∈ (A ×ˢ B).filter (fun x => x.1 + x.2 ≠ c),
              ((PS.filter fun p : ℕ => (p : ℤ) ∣ x.1 + x.2 - c).card : ℝ)) * τ
            ≤ (((A ×ˢ B).filter (fun x => x.1 + x.2 ≠ c)).card * (b * PS.card)) * τ := by
              gcongr
          _ ≤ ((A.card * B.card : ℝ) * (b * PS.card)) * τ := by gcongr
          _ = (A.card * B.card : ℝ) * b * (τ * PS.card) := by ring

lemma passing_transfer (A B R : Finset ℤ) (Rp θ K L : ℕ) (E : ℕ → Prop)
    (hrate : ((attemptSpaceP A Rp K L).card : ℝ) ≤ 2 * ((passingAttemptsP A B R Rp θ K L).card : ℝ)) :
    unifProb (passingAttemptsP A B R Rp θ K L) (fun x => E x.1) ≤
      2 * unifProb (primeSpaceP Rp) E := by
  classical
  have hq0 : 0 ≤ unifProb (primeSpaceP Rp) E := by unfold unifProb; positivity
  rcases (passingAttemptsP A B R Rp θ K L).eq_empty_or_nonempty with hemp | hne
  · rw [hemp]
    have h0 : unifProb (∅ : Finset (ℕ × (Fin K → A → Fin L))) (fun x => E x.1) = 0 := by
      simp [unifProb]
    rw [h0]; linarith
  unfold unifProb
  have hP : (0 : ℝ) < (passingAttemptsP A B R Rp θ K L).card := by exact_mod_cast hne.card_pos
  have hsub : (passingAttemptsP A B R Rp θ K L).filter (fun x => E x.1) ⊆
      (primeSpaceP Rp).filter E ×ˢ partitionsSpace A K L := by
    intro x hx
    simp only [passingAttemptsP, attemptSpaceP, Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨⟨hx.1.1.1, hx.2⟩, hx.1.1.2⟩
  have hcardA : ((attemptSpaceP A Rp K L).card : ℝ) =
      (primeSpaceP Rp).card * (partitionsSpace A K L).card := by
    unfold attemptSpaceP; rw [Finset.card_product]; push_cast; ring
  have h1 : (((passingAttemptsP A B R Rp θ K L).filter (fun x => E x.1)).card : ℝ) ≤
      ((primeSpaceP Rp).filter E).card * (partitionsSpace A K L).card := by
    have := Finset.card_le_card hsub
    rw [Finset.card_product] at this
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos (primeSpaceP Rp).card with h0 | hpos
  · exfalso
    have : ((attemptSpaceP A Rp K L).card : ℝ) = 0 := by rw [hcardA, h0]; simp
    have h2 : (passingAttemptsP A B R Rp θ K L).card ≤ (attemptSpaceP A Rp K L).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have : ((passingAttemptsP A B R Rp θ K L).card : ℝ) ≤ 0 := by
      calc ((passingAttemptsP A B R Rp θ K L).card : ℝ) ≤ (attemptSpaceP A Rp K L).card := by
            exact_mod_cast h2
        _ = 0 := this
    linarith
  have hPS : (0 : ℝ) < (primeSpaceP Rp).card := by exact_mod_cast hpos
  rw [div_le_iff₀ hP]
  have hQ : (0 : ℝ) ≤ (partitionsSpace A K L).card := Nat.cast_nonneg _
  calc (((passingAttemptsP A B R Rp θ K L).filter (fun x => E x.1)).card : ℝ)
      ≤ ((primeSpaceP Rp).filter E).card * (partitionsSpace A K L).card := h1
    _ = (((primeSpaceP Rp).filter E).card / (primeSpaceP Rp).card) *
          ((primeSpaceP Rp).card * (partitionsSpace A K L).card) := by
        field_simp
    _ ≤ (((primeSpaceP Rp).filter E).card / (primeSpaceP Rp).card) *
          (2 * ((passingAttemptsP A B R Rp θ K L).card : ℝ)) := by
        rw [← hcardA]; gcongr
    _ = 2 * (((primeSpaceP Rp).filter E).card / (primeSpaceP Rp).card) *
          (passingAttemptsP A B R Rp θ K L).card := by ring

lemma primeSpace_eq (Rp : ℕ) (hP : 2 ≤ Rp) :
    primeSpaceP Rp = (Finset.Icc ⌈(Rp : ℝ)⌉₊ ⌊2 * (Rp : ℝ)⌋₊).filter Nat.Prime := by
  have h1 : ⌈(Rp : ℝ)⌉₊ = Rp := Nat.ceil_natCast _
  have h2 : ⌊2 * (Rp : ℝ)⌋₊ = 2 * Rp := by
    rw [show (2 : ℝ) * (Rp : ℝ) = ((2 * Rp : ℕ) : ℝ) by push_cast; ring]
    exact Nat.floor_natCast _
  rw [h1, h2]
  unfold primeSpaceP
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2.le⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, lt_of_le_of_ne h2 ?_⟩, h3⟩
    rintro rfl
    exact Nat.not_prime_mul (by norm_num) (by omega) h3

lemma poly_sum (H κ n : ℕ) (u v : ℤ) (hu : PolyBounded H κ n u) (hv : PolyBounded H κ n v) :
    PolyBounded (2 * H + 2) (κ + 5) n (u + v) := by
  unfold PolyBounded at *
  have hbase : (1 : ℤ) ≤ (n : ℤ) + 2 := by omega
  have hpow : ((n : ℤ) + 2) ^ κ ≤ ((n : ℤ) + 2) ^ (κ + 5) := pow_le_pow_right₀ hbase (by omega)
  have hp0 : (0 : ℤ) ≤ ((n : ℤ) + 2) ^ κ := by positivity
  have hH : (0 : ℤ) ≤ (H : ℤ) := by positivity
  calc |u + v| ≤ |u| + |v| := abs_add_le _ _
    _ ≤ 2 * ((H : ℤ) * ((n : ℤ) + 2) ^ κ) := by linarith
    _ ≤ ((2 * H + 2 : ℕ) : ℤ) * ((n : ℤ) + 2) ^ (κ + 5) := by
        push_cast
        nlinarith

lemma poly_lift (H κ n : ℕ) (u : ℤ) (hu : PolyBounded H κ n u) :
    PolyBounded (2 * H + 2) (κ + 5) n u := by
  have := poly_sum H κ n u 0 hu (by unfold PolyBounded; simp; positivity)
  simpa using this

theorem main (H κ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A B R : Finset ℤ) (c : ℤ) (τ Rp θ K L : ℕ), B.card = A.card →
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      PolyBounded H κ A.card c → HeavyCoveredP A B R τ → 1 ≤ τ → 2 ≤ Rp → (Rp : ℝ) ≤ ((A.card : ℝ) + 2) ^ 5 →
      unifProb (primeSpaceP Rp)
          (fun p => 2 * τ < (unmarkedClass A B R p (residue p c)).card) ≤
        C * (A.card : ℝ) ^ 2 * Real.log ((A.card : ℝ) + 2) / (Rp * τ) ∧
      (((attemptSpaceP A Rp K L).card : ℝ) ≤ 2 * ((passingAttemptsP A B R Rp θ K L).card : ℝ) →
        unifProb (passingAttemptsP A B R Rp θ K L)
            (fun x => 2 * τ < (unmarkedClass A B R x.1 (residue x.1 c)).card) ≤
          2 * (C * (A.card : ℝ) ^ 2 * Real.log ((A.card : ℝ) + 2) / (Rp * τ))) := by
  obtain ⟨C₂, hC₂, h22⟩ := lemma_2_2 (2 * H + 2) (κ + 5)
  refine ⟨C₂, hC₂, ?_⟩
  intro A B R c τ Rp θ K L hBA hA hB hc hcov hτ1 hRp2 hRp5
  have hR2 : (2 : ℝ) ≤ (Rp : ℝ) := by exact_mod_cast hRp2
  have hRle : (Rp : ℝ) ≤ ((2 * H + 2 : ℕ) : ℝ) * ((A.card : ℝ) + 2) ^ (κ + 5) := by
    have h1 : ((A.card : ℝ) + 2) ^ 5 ≤ ((A.card : ℝ) + 2) ^ (κ + 5) :=
      pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg A.card : (0:ℝ) ≤ A.card)]) (by omega)
    have h2 : (1 : ℝ) ≤ ((2 * H + 2 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg H : (0:ℝ) ≤ H)]
    have h3 : (0 : ℝ) ≤ ((A.card : ℝ) + 2) ^ (κ + 5) := by positivity
    nlinarith
  set b := C₂ * Real.log ((A.card : ℝ) + 2) / (Rp : ℝ) with hbdef
  have hb0 : 0 ≤ b := by
    apply div_nonneg (mul_nonneg hC₂.le (Real.log_nonneg (by linarith [(Nat.cast_nonneg A.card : (0:ℝ) ≤ A.card)]))) (Nat.cast_nonneg _)
  have hdiv : ∀ x ∈ A ×ˢ B, x.1 + x.2 ≠ c →
      unifProb (primeSpaceP Rp) (fun p : ℕ => (p : ℤ) ∣ x.1 + x.2 - c) ≤ b := by
    intro x hx hne'
    rw [Finset.mem_product] at hx
    rw [primeSpace_eq Rp hRp2]
    exact h22 A.card (Rp : ℝ) (x.1 + x.2) c hne'
      (poly_sum H κ A.card _ _ (hA _ hx.1) (hB _ hx.2)) (poly_lift H κ A.card c hc) hR2 hRle
  have hPS : ∀ p ∈ primeSpaceP Rp, 0 < p := by
    intro p hp
    unfold primeSpaceP at hp
    exact (Finset.mem_filter.1 hp).2.pos
  have hfresh := fresh_bound A B R τ c (primeSpaceP Rp) hcov b hb0 hτ1 hdiv hPS
  rw [hBA] at hfresh
  have heq : (A.card * A.card : ℝ) * b / τ =
      C₂ * (A.card : ℝ) ^ 2 * Real.log ((A.card : ℝ) + 2) / (Rp * τ) := by
    rw [hbdef]; field_simp
  rw [heq] at hfresh
  refine ⟨hfresh, fun hrate => ?_⟩
  have h2 := passing_transfer A B R Rp θ K L
    (fun p => 2 * τ < (unmarkedClass A B R p (residue p c)).card) hrate
  exact le_trans h2 (by linarith)

end RS3_PB_lemma_4_6

open RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param in
theorem solution (H κ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A B R : Finset ℤ) (c : ℤ) (τ Rp θ K L : ℕ), B.card = A.card →
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      PolyBounded H κ A.card c → HeavyCoveredP A B R τ → 1 ≤ τ → 2 ≤ Rp → (Rp : ℝ) ≤ ((A.card : ℝ) + 2) ^ 5 →
      unifProb (primeSpaceP Rp)
          (fun p => 2 * τ < (unmarkedClass A B R p (residue p c)).card) ≤
        C * (A.card : ℝ) ^ 2 * Real.log ((A.card : ℝ) + 2) / (Rp * τ) ∧
      (((attemptSpaceP A Rp K L).card : ℝ) ≤ 2 * ((passingAttemptsP A B R Rp θ K L).card : ℝ) →
        unifProb (passingAttemptsP A B R Rp θ K L)
            (fun x => 2 * τ < (unmarkedClass A B R x.1 (residue x.1 c)).card) ≤
          2 * (C * (A.card : ℝ) ^ 2 * Real.log ((A.card : ℝ) + 2) / (Rp * τ))) :=
  RS3_PB_lemma_4_6.main H κ

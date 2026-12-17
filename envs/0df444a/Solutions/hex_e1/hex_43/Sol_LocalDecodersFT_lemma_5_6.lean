-- Prove2me | solution 1 for LocalDecodersFT.lemma_5_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:43:53.564801+00:00
-- url     : https://prove2.me/submissions/aab6719c-c4cf-42a0-bcae-f8c76815abc3

import Mathlib
import Definitions.hex_a6.hex_63.Def_LocalDecodersFT_ToricCA

open LocalDecodersFT

private lemma mem_hb (ρ : ℕ) (z x : Z2) : z ∈ halfBall ρ x ↔
    (z.1 - x.1).natAbs + (z.2 - x.2).natAbs ≤ ρ ∧ -(z.1 - x.1) ≤ z.2 - x.2 := Iff.rfl
private lemma mem_hb10 (ρ : ℕ) (z x : Z2) : z ∈ halfBall10 ρ x ↔
    ((z.1 - x.1).natAbs + (z.2 - x.2).natAbs ≤ ρ ∧ -(z.1 - x.1) ≤ z.2 - x.2) ∧ z.1 ≤ x.1 := Iff.rfl
private lemma mem_hb01 (ρ : ℕ) (z x : Z2) : z ∈ halfBall01 ρ x ↔
    ((z.1 - x.1).natAbs + (z.2 - x.2).natAbs ≤ ρ ∧ -(z.1 - x.1) ≤ z.2 - x.2) ∧ z.2 ≤ x.2 := Iff.rfl
private lemma srcX_c10 (r : Z2) : Chan.srcX .c10 r = (r.1 + 1, r.2) := by
  obtain ⟨r1, r2⟩ := r; simp [Chan.srcX, Chan.i, xhat]
private lemma srcY_c01 (r : Z2) : Chan.srcY .c01 r = (r.1, r.2 + 1) := by
  obtain ⟨r1, r2⟩ := r; simp [Chan.srcY, Chan.j, yhat]
private lemma sub_xhat (x1 x2 : ℤ) : ((x1, x2) : Z2) - xhat = (x1 - 1, x2) := by
  simp [xhat]
private lemma sub_yhat (x1 x2 : ℤ) : ((x1, x2) : Z2) - yhat = (x1, x2 - 1) := by
  simp [yhat]

private lemma step_grow' (R : ToricState) (clk : ℕ) (hclk : clk ≤ 1) (ch : Chan) (r : Z2)
    (hsrc : R.m ch (ch.srcX r) = true ∨ R.m ch (ch.srcY r) = true) :
    (toricStepWith 3 clk R.s R).m ch r = true := by
  simp only [toricStepWith]
  split_ifs with h1 h2 h3
  · rfl
  · have hc : decide (clk + 2 ≤ 3) = true := by simp; omega
    rw [hc, Bool.and_true]
    rcases hsrc with h | h <;> simp [h]
  · subst h3
    have hm : R.m .c00 r = true := by simpa using h2
    simp only [ToricState.toom, hm, Bool.true_and]
    rcases hsrc with h | h <;> simp [h]
  · have hm : R.m ch r = true := by simpa using h2
    simp only [ToricState.toom, hm, Bool.true_and]
    rcases hsrc with h | h <;> simp [h]

private lemma step_persist (R : ToricState) (clk : ℕ) (ch : Chan) (r : Z2)
    (hm : R.m ch r = true)
    (hret : R.toom ch r = true ∨ (R.m .c00 r = true ∧ R.toom .c00 r = true)) :
    (toricStepWith 3 clk R.s R).m ch r = true := by
  simp only [toricStepWith]
  split_ifs with h1 h2 h3
  · rfl
  · rw [hm] at h2; exact absurd h2 (by decide)
  · subst h3
    rcases hret with h | h
    · exact h
    · exact h.2
  · rcases hret with h | h
    · simp [h]
    · simp [h.1, h.2]

private lemma step_incoming (R : ToricState) (clk : ℕ) (ch : Chan) (r : Z2)
    (hinc : R.incomingS R.s clk r) :
    (toricStepWith 3 clk R.s R).m ch r = true := by
  simp only [toricStepWith]
  rw [if_pos (Or.inr hinc)]

theorem solution (st : ToricState) (t0 t : ℕ) (ht : t0 + 1 ≤ t) (ρ : ℕ) (x x' : Z2)
    (hdef : (toricRunFrom 3 st t0 (t - 1)).s x = 1)
    (hsurv : (toricRunFrom 3 st t0 (t - 1)).survives ((t - 1) % 3) x)
    (hnext : x' = (toricRunFrom 3 st t0 (t - 1)).next ((t - 1) % 3) x)
    (hmove : x' = x - xhat ∨ x' = x - yhat)
    (hfill : HalfBallFilled (toricRunFrom 3 st t0 (t - 1)) ρ x)
    (hretain : ∀ z ∈ halfBall ρ x' ∩ halfBall ρ x, ∀ ch,
      (toricRunFrom 3 st t0 (t - 1)).m ch z = true →
        (toricRunFrom 3 st t0 (t - 1)).toom ch z = true ∨
          ((toricRunFrom 3 st t0 (t - 1)).m .c00 z = true ∧
            (toricRunFrom 3 st t0 (t - 1)).toom .c00 z = true)) :
    HalfBallFilled (toricRunFrom 3 st t0 t) ρ x' := by
  set R := toricRunFrom 3 st t0 (t - 1) with hR
  set clk := (t - 1) % 3 with hclk
  have hrun : toricRunFrom 3 st t0 t = toricStepWith 3 clk R.s R := by
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    rw [toricRunFrom, if_neg (by omega)]
    simp only [hR, hclk, Nat.add_sub_cancel]
    rfl
  rw [hrun]
  have persist : ∀ z ∈ halfBall ρ x' ∩ halfBall ρ x, ∀ ch, R.m ch z = true →
      (toricStepWith 3 clk R.s R).m ch z = true :=
    fun z hz ch hm => step_persist R clk ch z hm (hretain z hz ch hm)
  obtain ⟨x1, x2⟩ := x
  rcases hmove with hx' | hx'
  · -- the defect moves left
    have hL : R.movesLeft clk (x1, x2) := by
      by_contra hL
      rw [hnext] at hx'
      unfold ToricState.next at hx'
      rw [if_neg hL] at hx'
      split_ifs at hx' with hD
      · simp [xhat, yhat, Prod.ext_iff] at hx' <;> omega
      · simp [xhat, Prod.ext_iff] at hx' <;> omega
    have hc0 : clk = 0 := hL.2.1
    have hinc : R.incomingS R.s clk x' := by
      left
      rw [hx', show (x1, x2) - xhat + xhat = (x1, x2) by simp [xhat]]
      exact hL
    rw [sub_xhat] at hx'
    subst hx'
    have h10 : ∀ z ∈ halfBall10 ρ (x1 - 1, x2),
        (toricStepWith 3 clk R.s R).m .c10 z = true := by
      intro z hz
      apply step_grow' R clk (by omega) .c10 z
      left
      apply hfill.2.1
      obtain ⟨z1, z2⟩ := z
      rw [srcX_c10]
      rw [mem_hb10] at hz ⊢
      simp only at hz ⊢
      omega
    have h01 : ∀ z ∈ halfBall01 ρ (x1 - 1, x2),
        (toricStepWith 3 clk R.s R).m .c01 z = true := by
      intro z hz
      by_cases hzx : z ∈ halfBall ρ (x1, x2)
      · apply persist z ⟨hz.1, hzx⟩
        apply hfill.2.2
        refine ⟨hzx, ?_⟩
        obtain ⟨z1, z2⟩ := z
        rw [mem_hb01] at hz
        simp only [Set.mem_setOf_eq] at hz ⊢
        omega
      · by_cases hzx' : z = (x1 - 1, x2)
        · rw [hzx']; exact step_incoming R clk .c01 _ hinc
        · apply step_grow' R clk (by omega) .c01 z
          right
          apply hfill.2.2
          obtain ⟨z1, z2⟩ := z
          rw [srcY_c01]
          rw [mem_hb01] at hz ⊢
          rw [mem_hb] at hzx
          simp only [Prod.ext_iff] at hzx'
          simp only at hz hzx hzx' ⊢
          omega
    refine ⟨?_, h10, h01⟩
    intro z hz
    by_cases hzx : z ∈ halfBall ρ (x1, x2)
    · obtain ⟨ch, hch⟩ := hfill.1 z hzx
      exact ⟨ch, persist z ⟨hz, hzx⟩ ch hch⟩
    · obtain ⟨z1, z2⟩ := z
      by_cases hs : z1 ≤ x1 - 1
      · exact ⟨.c10, h10 _ ⟨hz, hs⟩⟩
      · refine ⟨.c01, h01 _ ⟨hz, ?_⟩⟩
        rw [mem_hb] at hz hzx
        simp only [Set.mem_setOf_eq] at hz hzx ⊢
        omega
  · -- the defect moves down
    have hD : R.movesDown clk (x1, x2) := by
      by_contra hD
      rw [hnext] at hx'
      unfold ToricState.next at hx'
      split_ifs at hx' with hL
      · simp [xhat, yhat, Prod.ext_iff] at hx' <;> omega
      · simp [yhat, Prod.ext_iff] at hx' <;> omega
    have hc0 : clk = 0 := hD.2.1
    have hinc : R.incomingS R.s clk x' := by
      right
      rw [hx', show (x1, x2) - yhat + yhat = (x1, x2) by simp [yhat]]
      exact hD
    rw [sub_yhat] at hx'
    subst hx'
    have h01 : ∀ z ∈ halfBall01 ρ (x1, x2 - 1),
        (toricStepWith 3 clk R.s R).m .c01 z = true := by
      intro z hz
      apply step_grow' R clk (by omega) .c01 z
      right
      apply hfill.2.2
      obtain ⟨z1, z2⟩ := z
      rw [srcY_c01]
      rw [mem_hb01] at hz ⊢
      simp only at hz ⊢
      omega
    have h10 : ∀ z ∈ halfBall10 ρ (x1, x2 - 1),
        (toricStepWith 3 clk R.s R).m .c10 z = true := by
      intro z hz
      by_cases hzx : z ∈ halfBall ρ (x1, x2)
      · apply persist z ⟨hz.1, hzx⟩
        apply hfill.2.1
        refine ⟨hzx, ?_⟩
        obtain ⟨z1, z2⟩ := z
        rw [mem_hb10] at hz
        simp only [Set.mem_setOf_eq] at hz ⊢
        omega
      · by_cases hzx' : z = (x1, x2 - 1)
        · rw [hzx']; exact step_incoming R clk .c10 _ hinc
        · apply step_grow' R clk (by omega) .c10 z
          left
          apply hfill.2.1
          obtain ⟨z1, z2⟩ := z
          rw [srcX_c10]
          rw [mem_hb10] at hz ⊢
          rw [mem_hb] at hzx
          simp only [Prod.ext_iff] at hzx'
          simp only at hz hzx hzx' ⊢
          omega
    refine ⟨?_, h10, h01⟩
    intro z hz
    by_cases hzx : z ∈ halfBall ρ (x1, x2)
    · obtain ⟨ch, hch⟩ := hfill.1 z hzx
      exact ⟨ch, persist z ⟨hz, hzx⟩ ch hch⟩
    · obtain ⟨z1, z2⟩ := z
      by_cases hs : z2 ≤ x2 - 1
      · exact ⟨.c01, h01 _ ⟨hz, hs⟩⟩
      · refine ⟨.c10, h10 _ ⟨hz, ?_⟩⟩
        rw [mem_hb] at hz hzx
        simp only [Set.mem_setOf_eq] at hz hzx ⊢
        omega

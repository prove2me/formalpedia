-- Prove2me | solution 1 for CommitFrontRun.guess_value
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T00:25:14.393665+00:00
-- url     : https://prove2.me/submissions/faa11e0f-5d6c-49d4-ba75-0df7f11e277f

import Mathlib
import Definitions.hex_e2.hex_5b.Def_CommitFrontRun_Model_payoffB
import Definitions.hex_75.hex_82.Def_CommitFrontRun_Model_piValue

open CommitFrontRun

lemma cfr_sum_bcommit {Msg : Type} [Fintype Msg] [DecidableEq Msg] (g : BCommit Msg → ℝ) :
    ∑ o, g o = g BCommit.none + g BCommit.clone + ∑ σ, g (BCommit.guess σ) := by
  have hu : (Finset.univ : Finset (BCommit Msg)) =
      insert BCommit.none (insert BCommit.clone
        (Finset.univ.map ⟨BCommit.guess, fun a b h => by cases h; rfl⟩)) := by
    ext o; cases o <;> simp
    exact ⟨_, rfl⟩
  rw [hu, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_map, ← add_assoc]
  rfl

open Classical in
theorem solution {S Msg : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype Msg] [DecidableEq Msg] [Nonempty Msg] (M : Model S Msg)
    (A : StratA S) (hcommit : ∀ s, A.commit s = if M.sends s then 1 else 0)
    (hreveal : ∀ s, M.sends s → A.reveal s = 1) :
    IsGreatest {v | ∃ B : StratB Msg, B.μ BCommit.none = 0 ∧ B.μ BCommit.clone = 0 ∧
        v = M.payoffB A B}
        ((∑ s, M.p s * (if M.sends s then (1 : ℝ) else 0)) * (M.β * M.piValue - M.c)) ∧
      IsGreatest {v | ∃ B : StratB Msg, v = M.payoffB A B}
        ((∑ s, M.p s * (if M.sends s then (1 : ℝ) else 0)) * max (M.β * M.piValue - M.c) 0) := by
  set P := ∑ s, M.p s * (if M.sends s then (1 : ℝ) else 0) with hP
  set h : Msg → ℝ := fun σ =>
    ∑ s, M.p s * (if M.sends s then max (M.q * M.PtB σ (M.σA s) s - M.f) 0 else 0) with hh
  have hpi : M.piValue = Finset.univ.sup' Finset.univ_nonempty (fun σ => h σ / P) := rfl
  have hw : ∀ s, 0 ≤ M.p s * (if M.sends s then (1 : ℝ) else 0) := by
    intro s; split_ifs <;> simp [M.p_nonneg s]
  have hP0 : 0 ≤ P := Finset.sum_nonneg (fun s _ => hw s)
  have hh0 : ∀ σ, 0 ≤ h σ := by
    intro σ
    apply Finset.sum_nonneg
    intro s _
    split_ifs
    · exact mul_nonneg (M.p_nonneg s) (le_max_right _ _)
    · simp
  have hPz : P = 0 → ∀ σ, h σ = 0 := by
    intro hz σ
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hw s)).1 hz
    apply Finset.sum_eq_zero
    intro s _
    have := hz' s (Finset.mem_univ s)
    split_ifs at this ⊢ with hs
    · rw [mul_one] at this; rw [this, zero_mul]
    · simp
  have hle : ∀ σ, h σ ≤ P * M.piValue := by
    intro σ
    rcases hP0.lt_or_eq with hpos | hz
    · have : h σ / P ≤ M.piValue := by
        rw [hpi]; exact Finset.le_sup' (fun σ => h σ / P) (Finset.mem_univ σ)
      rw [div_le_iff₀ hpos] at this; linarith
    · rw [hPz hz.symm σ, ← hz, zero_mul]
  have hatt : ∃ σ, h σ = P * M.piValue := by
    obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun σ => h σ / P)
    refine ⟨σ, ?_⟩
    rcases hP0.lt_or_eq with hpos | hz
    · rw [hpi, hσ]; field_simp
    · rw [hPz hz.symm σ, ← hz, zero_mul]
  have hpi0 : 0 ≤ P * M.piValue := le_trans (hh0 (Classical.arbitrary Msg)) (hle _)
  -- payoff formula
  have hpay : ∀ B : StratB Msg, M.payoffB A B = -M.c * (1 - B.μ BCommit.none) * P +
      M.β * ∑ σ, B.μ (BCommit.guess σ) * ∑ s, M.p s * (if M.sends s then
        B.fire σ (M.σA s) * (M.q * M.PtB σ (M.σA s) s - M.f) else 0) := by
    intro B
    calc M.payoffB A B = ∑ s, (-M.c * (1 - B.μ BCommit.none) *
          (M.p s * (if M.sends s then (1 : ℝ) else 0)) +
          M.β * ∑ σ, B.μ (BCommit.guess σ) * (M.p s * (if M.sends s then
            B.fire σ (M.σA s) * (M.q * M.PtB σ (M.σA s) s - M.f) else 0))) := by
          rw [Model.payoffB]
          apply Finset.sum_congr rfl
          intro s _
          rw [hcommit s]
          by_cases hs : M.sends s
          · rw [hreveal s hs]
            simp only [if_pos hs, mul_one]
            have : ∑ σ, B.μ (BCommit.guess σ) * (M.p s *
                (B.fire σ (M.σA s) * (M.q * M.PtB σ (M.σA s) s - M.f))) =
                M.p s * ∑ σ, B.μ (BCommit.guess σ) * B.fire σ (M.σA s) *
                  (M.q * M.PtB σ (M.σA s) s - M.f) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
            rw [this]; ring
          · simp [hs]
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
          simp only [Finset.mul_sum]
          rw [hP, Finset.mul_sum]
  -- upper bound
  have hub : ∀ B : StratB Msg, M.payoffB A B ≤
      (1 - B.μ BCommit.none) * P * (M.β * M.piValue - M.c) := by
    intro B
    rw [hpay]
    have hsum := B.μ_sum
    rw [cfr_sum_bcommit] at hsum
    have hcl := B.μ_nonneg BCommit.clone
    have hinner : ∑ σ, B.μ (BCommit.guess σ) * ∑ s, M.p s * (if M.sends s then
        B.fire σ (M.σA s) * (M.q * M.PtB σ (M.σA s) s - M.f) else 0) ≤
        ∑ σ, B.μ (BCommit.guess σ) * (P * M.piValue) := by
      apply Finset.sum_le_sum
      intro σ _
      apply mul_le_mul_of_nonneg_left _ (B.μ_nonneg _)
      refine le_trans ?_ (hle σ)
      apply Finset.sum_le_sum
      intro s _
      split_ifs
      · apply mul_le_mul_of_nonneg_left _ (M.p_nonneg s)
        obtain ⟨h0, h1⟩ := B.fire_mem σ (M.σA s)
        rcases le_total 0 (M.q * M.PtB σ (M.σA s) s - M.f) with hv | hv
        · rw [max_eq_left hv]; nlinarith
        · rw [max_eq_right hv]; nlinarith
      · simp
    rw [← Finset.sum_mul] at hinner
    have hβ := M.β_nonneg
    have : M.β * (∑ σ, B.μ (BCommit.guess σ) * ∑ s, M.p s * (if M.sends s then
        B.fire σ (M.σA s) * (M.q * M.PtB σ (M.σA s) s - M.f) else 0)) ≤
        M.β * ((1 - B.μ BCommit.none) * (P * M.piValue)) := by
      apply mul_le_mul_of_nonneg_left _ hβ
      refine le_trans hinner ?_
      apply mul_le_mul_of_nonneg_right _ hpi0
      linarith
    nlinarith
  -- the guessing strategy that attains the bound
  obtain ⟨σ₀, hσ₀⟩ := hatt
  let Bg : StratB Msg :=
    { μ := fun o => if o = BCommit.guess σ₀ then 1 else 0
      μ_nonneg := fun o => by split_ifs <;> norm_num
      μ_sum := by simp
      fire := fun σ m => if ∃ s, M.σA s = m ∧ 0 < M.q * M.PtB σ m s - M.f then 1 else 0
      fire_mem := fun σ m => by split_ifs <;> norm_num }
  have hBg : M.payoffB A Bg = P * (M.β * M.piValue - M.c) := by
    rw [hpay]
    have hfire : ∀ s, Bg.fire σ₀ (M.σA s) * (M.q * M.PtB σ₀ (M.σA s) s - M.f) =
        max (M.q * M.PtB σ₀ (M.σA s) s - M.f) 0 := by
      intro s
      show (if ∃ t, M.σA t = M.σA s ∧ 0 < M.q * M.PtB σ₀ (M.σA s) t - M.f then (1 : ℝ) else 0) *
        _ = _
      split_ifs with hex
      · obtain ⟨t, ht, hpos⟩ := hex
        rw [M.σA_injective ht] at hpos
        rw [one_mul, max_eq_left hpos.le]
      · push Not at hex
        rw [zero_mul, max_eq_right (hex s rfl)]
    have hsel : ∀ σ, Bg.μ (BCommit.guess σ) = if σ = σ₀ then 1 else 0 := by
      intro σ; show (if BCommit.guess σ = BCommit.guess σ₀ then (1 : ℝ) else 0) = _
      simp
    simp only [hsel, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hnone : Bg.μ BCommit.none = 0 := by
      show (if BCommit.none = BCommit.guess σ₀ then (1 : ℝ) else 0) = 0
      simp
    rw [hnone]
    have : ∑ s, M.p s * (if M.sends s then Bg.fire σ₀ (M.σA s) *
        (M.q * M.PtB σ₀ (M.σA s) s - M.f) else 0) = h σ₀ := by
      apply Finset.sum_congr rfl
      intro s _
      rw [hfire]
    rw [this, hσ₀]; ring
  have hBgn : Bg.μ BCommit.none = 0 := by
    show (if BCommit.none = BCommit.guess σ₀ then (1 : ℝ) else 0) = 0
    simp
  have hBgc : Bg.μ BCommit.clone = 0 := by
    show (if BCommit.clone = BCommit.guess σ₀ then (1 : ℝ) else 0) = 0
    simp
  -- the strategy that never commits
  let Bn : StratB Msg :=
    { μ := fun o => if o = BCommit.none then 1 else 0
      μ_nonneg := fun o => by split_ifs <;> norm_num
      μ_sum := by simp
      fire := fun _ _ => 0
      fire_mem := fun _ _ => by norm_num }
  have hBn : M.payoffB A Bn = 0 := by
    rw [hpay]
    simp [Bn]
  refine ⟨⟨⟨Bg, hBgn, hBgc, hBg.symm⟩, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro v ⟨B, hn, -, rfl⟩
    have := hub B
    rw [hn, sub_zero, one_mul] at this
    exact this
  · rcases le_total 0 (M.β * M.piValue - M.c) with hpos | hneg
    · exact ⟨Bg, by rw [hBg, max_eq_left hpos]⟩
    · exact ⟨Bn, by rw [hBn, max_eq_right hneg, mul_zero]⟩
  · rintro v ⟨B, rfl⟩
    have := hub B
    have hn0 := B.μ_nonneg BCommit.none
    have hn1 : B.μ BCommit.none ≤ 1 := by
      have hsum := B.μ_sum
      rw [cfr_sum_bcommit] at hsum
      have := B.μ_nonneg BCommit.clone
      have : 0 ≤ ∑ σ, B.μ (BCommit.guess σ) := Finset.sum_nonneg (fun σ _ => B.μ_nonneg _)
      linarith
    have hm := le_max_left (M.β * M.piValue - M.c) 0
    have hm0 := le_max_right (M.β * M.piValue - M.c) 0
    have hA : (1 - B.μ BCommit.none) * P * (M.β * M.piValue - M.c) ≤
        (1 - B.μ BCommit.none) * P * max (M.β * M.piValue - M.c) 0 :=
      mul_le_mul_of_nonneg_left hm (mul_nonneg (by linarith) hP0)
    have hB : (1 - B.μ BCommit.none) * P * max (M.β * M.piValue - M.c) 0 ≤
        P * max (M.β * M.piValue - M.c) 0 := by
      have := mul_nonneg hP0 hm0
      nlinarith
    linarith

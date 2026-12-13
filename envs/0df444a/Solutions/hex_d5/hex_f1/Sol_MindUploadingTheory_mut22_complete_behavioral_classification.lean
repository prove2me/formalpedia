-- Prove2me | solution 1 for MindUploadingTheory.mut22_complete_behavioral_classification
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T05:24:52.552667+00:00
-- url     : https://prove2.me/submissions/4db76d4c-cc2d-4032-b23e-7afb2164bfae

import Definitions.hex_5d.hex_e6.Def_MUT_ShortTermSynapse
open scoped BigOperators
open Set Filter
open MindUploadingTheory

theorem solution (p q : MUT_STPParameter) (hp : MUT_STPValid p) (hq : MUT_STPValid q) :
    MUT_STPBehaviorEquivalent p q ↔
      (p.weight * p.release = 0 ∧ q.weight * q.release = 0) ∨ p = q := by
  obtain ⟨w, ρ, τ, i⟩ := p
  obtain ⟨w', ρ', τ', i'⟩ := q
  simp only [MUT_STPValid] at hp hq
  obtain ⟨hw, hρ0, hρ1, hτ, hi0, hi1⟩ := hp
  obtain ⟨hw', hρ0', hρ1', hτ', hi0', hi1'⟩ := hq
  have lim : ∀ (c k τ : ℝ), 0 < τ →
      Tendsto (fun d : ℝ => c * (1 - k * Real.exp (-d / τ))) atTop (nhds c) := by
    intro c k τ hτ
    have h1 : Tendsto (fun d : ℝ => Real.exp (-(d / τ))) atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const hτ)
    have h2 := ((h1.const_mul k).const_sub 1).const_mul c
    simpa [neg_div] using h2
  have aux : ∀ (c c' k k' τ τ' : ℝ), c = 0 → c' ≠ 0 → 0 ≤ k' → k' ≤ 1 → 0 < τ' →
      (∀ d : ℝ, 0 < d → c * (1 - k * Real.exp (-d / τ)) = c' * (1 - k' * Real.exp (-d / τ'))) →
      False := by
    intro c c' k k' τ τ' hc hc' hk0 hk1 hτ' H
    have := H 1 one_pos
    rw [hc, zero_mul] at this
    have h3 : 1 - k' * Real.exp (-1 / τ') = 0 := by
      rcases mul_eq_zero.mp this.symm with h | h
      · exact absurd h hc'
      · exact h
    have e1 : Real.exp (-1 / τ') < 1 := by
      have := Real.exp_lt_exp.2 (show -1 / τ' < 0 by apply div_neg_of_neg_of_pos <;> linarith)
      simpa using this
    have e2 := Real.exp_pos (-1 / τ')
    have : k' * Real.exp (-1 / τ') ≤ Real.exp (-1 / τ') := mul_le_of_le_one_left e2.le hk1
    linarith
  constructor
  · intro h
    have H0 : w * ρ * i = w' * ρ' * i' := by
      have := congrArg (fun l => List.getD l 0 0) (h [] (by simp))
      exact this
    have H1 : ∀ d : ℝ, 0 < d → w * ρ * (1 - (1 - (1 - ρ) * i) * Real.exp (-d / τ))
        = w' * ρ' * (1 - (1 - (1 - ρ') * i') * Real.exp (-d / τ')) := by
      intro d hd
      have := congrArg (fun l => List.getD l 1 0) (h [d] (by simpa using hd))
      exact this
    have H2 : ∀ d1 d2 : ℝ, 0 < d1 → 0 < d2 →
        w * ρ * (1 - (1 - (1 - ρ) * (1 - (1 - (1 - ρ) * i) * Real.exp (-d1 / τ))) * Real.exp (-d2 / τ))
        = w' * ρ' * (1 - (1 - (1 - ρ') * (1 - (1 - (1 - ρ') * i') * Real.exp (-d1 / τ'))) * Real.exp (-d2 / τ')) := by
      intro d1 d2 h1 h2
      have := congrArg (fun l => List.getD l 2 0)
        (h [d1, d2] (by intro d hd; simp at hd; rcases hd with rfl | rfl <;> assumption))
      exact this
    by_cases hc : w * ρ = 0
    · by_cases hc' : w' * ρ' = 0
      · left; exact ⟨hc, hc'⟩
      · exfalso
        refine aux (w * ρ) (w' * ρ') (1 - (1 - ρ) * i) (1 - (1 - ρ') * i') τ τ' hc hc' ?_ ?_ hτ' H1
        · nlinarith [mul_nonneg (sub_nonneg.2 hρ1') hi0']
        · nlinarith [mul_nonneg hρ0' hi0', mul_nonneg (sub_nonneg.2 hρ1') hi0']
    · by_cases hc' : w' * ρ' = 0
      · exfalso
        refine aux (w' * ρ') (w * ρ) (1 - (1 - ρ') * i') (1 - (1 - ρ) * i) τ' τ hc' hc ?_ ?_ hτ
          (fun d hd => (H1 d hd).symm)
        · nlinarith [mul_nonneg (sub_nonneg.2 hρ1) hi0]
        · nlinarith [mul_nonneg hρ0 hi0, mul_nonneg (sub_nonneg.2 hρ1) hi0]
      · right
        have cpos : 0 < w * ρ := lt_of_le_of_ne (mul_nonneg hw hρ0) (Ne.symm hc)
        have ρpos : 0 < ρ := lt_of_le_of_ne hρ0 (by rintro rfl; simp at hc)
        have ρpos' : 0 < ρ' := lt_of_le_of_ne hρ0' (by rintro rfl; simp at hc')
        have cc : w * ρ = w' * ρ' := by
          apply tendsto_nhds_unique (lim (w * ρ) (1 - (1 - ρ) * i) τ hτ)
          refine ((lim (w' * ρ') (1 - (1 - ρ') * i') τ' hτ').congr' ?_)
          filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd using (H1 d hd).symm
        have hkE : ∀ d : ℝ, 0 < d →
            (1 - (1 - ρ) * i) * Real.exp (-d / τ) = (1 - (1 - ρ') * i') * Real.exp (-d / τ') := by
          intro d hd
          have := H1 d hd
          rw [← cc] at this
          have := mul_left_cancel₀ hc this
          linarith
        have kpos : 0 < 1 - (1 - ρ) * i := by nlinarith
        have kpos' : 0 < 1 - (1 - ρ') * i' := by nlinarith
        have k1 : 1 - (1 - ρ) * i ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.2 hρ1) hi0]
        have ex2 : ∀ t : ℝ, Real.exp (-2 / t) = Real.exp (-1 / t) * Real.exp (-1 / t) := by
          intro t; rw [← Real.exp_add]; congr 1; ring
        have h1 := hkE 1 one_pos
        have h2 := hkE 2 two_pos
        rw [ex2, ex2] at h2
        have hE : Real.exp (-1 / τ) = Real.exp (-1 / τ') := by
          have a1 := Real.exp_pos (-1 / τ)
          have a2 := Real.exp_pos (-1 / τ')
          have : ((1 - (1 - ρ') * i') * Real.exp (-1 / τ')) * Real.exp (-1 / τ)
              = ((1 - (1 - ρ') * i') * Real.exp (-1 / τ')) * Real.exp (-1 / τ') := by
            calc _ = ((1 - (1 - ρ) * i) * Real.exp (-1 / τ)) * Real.exp (-1 / τ) := by rw [h1]
              _ = (1 - (1 - ρ) * i) * (Real.exp (-1 / τ) * Real.exp (-1 / τ)) := by ring
              _ = _ := by rw [h2]; ring
          exact mul_left_cancel₀ (mul_pos kpos' a2).ne' this
        have hτe : τ = τ' := by
          have := Real.exp_injective hE
          rw [neg_div, neg_div] at this
          have h3 : (1:ℝ) / τ = 1 / τ' := by linarith
          calc τ = 1 / (1 / τ) := by field_simp
            _ = 1 / (1 / τ') := by rw [h3]
            _ = τ' := by field_simp
        subst hτe
        have hk : 1 - (1 - ρ) * i = 1 - (1 - ρ') * i' :=
          mul_right_cancel₀ (Real.exp_pos _).ne' h1
        have hii : i = i' := by
          rw [← cc] at H0
          exact mul_left_cancel₀ hc H0
        subst hii
        have hr1 : 0 < 1 - (1 - (1 - ρ) * i) * Real.exp (-1 / τ) := by
          have e1 : Real.exp (-1 / τ) < 1 := by
            have := Real.exp_lt_exp.2 (show -1 / τ < 0 by apply div_neg_of_neg_of_pos <;> linarith)
            simpa using this
          have e2 := Real.exp_pos (-1 / τ)
          have : (1 - (1 - ρ) * i) * Real.exp (-1 / τ) ≤ Real.exp (-1 / τ) :=
            mul_le_of_le_one_left e2.le k1
          linarith
        have hρe : ρ = ρ' := by
          have H := H2 1 1 one_pos one_pos
          rw [← hk, ← cc] at H
          have H := mul_left_cancel₀ hc H
          have e2 := Real.exp_pos (-1 / τ)
          have h4 : ((1 - ρ) * (1 - (1 - (1 - ρ) * i) * Real.exp (-1 / τ))) * Real.exp (-1 / τ)
              = ((1 - ρ') * (1 - (1 - (1 - ρ) * i) * Real.exp (-1 / τ))) * Real.exp (-1 / τ) := by
            linarith
          have h5 := mul_right_cancel₀ e2.ne' h4
          have := mul_right_cancel₀ hr1.ne' h5
          linarith
        subst hρe
        have hwe : w = w' := mul_right_cancel₀ ρpos.ne' cc
        subst hwe
        rfl
  · rintro (⟨h1, h2⟩ | h)
    · intro ds _
      have key : ∀ (ds : List ℝ) (r r' : ℝ),
          MUT_STPTrainFrom ⟨w, ρ, τ, i⟩ r ds = MUT_STPTrainFrom ⟨w', ρ', τ', i'⟩ r' ds := by
        intro ds
        induction ds with
        | nil =>
          intro r r'
          simp only [MUT_STPTrainFrom, MUT_STPAmplitude] at *
          rw [h1, h2]; simp
        | cons d ds ih =>
          intro r r'
          simp only [MUT_STPTrainFrom, MUT_STPAmplitude] at *
          rw [h1, h2]
          simp only [zero_mul, List.cons.injEq, true_and]
          exact ih _ _
      exact key _ _ _
    · intro ds _; rw [h]

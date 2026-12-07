-- Prove2me | solution 1 for DealerDissem.RankFree.proof_thm1_le_q_mul
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:33:39.647981+00:00
-- url     : https://prove2.me/submissions/027a5d69-b786-4013-bb5e-ac384274fc60

import Mathlib
import Definitions.hex_47.hex_df.Def_DealerDissem_RankFree_Model

open MeasureTheory DealerDissem.RankFree

theorem solution (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ)
    (Ω : ℝ → ℝ) (hΩb : BoundedOnNonneg Ω) (hΩc : ContinuousOn Ω (Set.Ici 0))
    (hΩ : SolvesCollected P μ Ω) :
    ∀ z, 0 ≤ z → Ω z ≤ P.q * z := by
  have := hμ.prob
  obtain ⟨C, hC⟩ := hΩb
  have hq0 := P.hq0
  have hq1 := P.hq1
  set S := (fun z => Ω z - P.q * z) '' Set.Ici 0 with hS
  have hbdd : BddAbove S := by
    refine ⟨C, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have h1 := (abs_le.mp (hC z hz)).2
    have : 0 ≤ P.q * z := mul_nonneg hq0.le hz
    simp only; linarith
  have hne : S.Nonempty := ⟨_, 0, Set.self_mem_Ici, rfl⟩
  set D := sSup S
  have hle : ∀ z, 0 ≤ z → Ω z - P.q * z ≤ D := fun z hz =>
    le_csSup hbdd ⟨z, hz, rfl⟩
  have hD0 : 0 ≤ D := by
    have := hle 0 le_rfl
    rw [hΩ.1] at this; simpa using this
  have hstep : ∀ y, 0 ≤ y → Ω y - P.q * y ≤ P.q * D := by
    intro y hy
    rcases hy.eq_or_lt with rfl | hy'
    · rw [hΩ.1]; simp; exact mul_nonneg hq0.le hD0
    rw [hΩ.2 y hy']
    have : sSup (objective P μ Ω y '' Set.Icc 0 y) ≤ P.q * y + P.q * D := by
      apply csSup_le ((Set.nonempty_Icc.mpr hy'.le).image _)
      rintro _ ⟨ω, ⟨hω0, hωy⟩, rfl⟩
      unfold objective
      have hH0 : 0 ≤ survival μ ω := ENNReal.toReal_nonneg
      have hH1 : survival μ ω ≤ 1 := by
        unfold survival
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
      have hO := hle (y - ω) (by linarith)
      rcases le_or_gt 0 (ω + Ω (y - ω)) with hpos | hneg
      · have h1 : P.q * survival μ ω * (ω + Ω (y - ω)) ≤ P.q * (ω + Ω (y - ω)) := by
          have := mul_le_mul_of_nonneg_right hH1 hpos
          nlinarith
        have h2 : P.q * (y - ω) ≤ y - ω := by nlinarith
        nlinarith
      · have : P.q * survival μ ω * (ω + Ω (y - ω)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hq0.le hH0) hneg.le
        nlinarith [mul_nonneg hq0.le hy, mul_nonneg hq0.le hD0]
    linarith
  have hDq : D ≤ P.q * D := csSup_le hne (by rintro _ ⟨z, hz, rfl⟩; exact hstep z hz)
  have hD : D ≤ 0 := by nlinarith
  intro z hz
  linarith [hle z hz]

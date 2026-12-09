-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.controlledReserveCompactBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:51:48.855318+00:00
-- url     : https://prove2.me/submissions/c9986d6d-abfe-4e58-a24e-2c0b85bff936

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (T : ℝ≥0) (ω : Ω) :
    ∃ n : ℕ, ∀ s ≤ T, riskProcess L x D s ω ∈ Icc (-((n:ℝ)+1)) ((n:ℝ)+1) := by
  let f (s : ℝ≥0) := L.X s ω
  have hf : ProbabilityTheory.IsCadlag f := fun t => ⟨L.rightCont ω t,by
    rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ t from bot_le) with ht | ht
    · have hEmpty : Iio (0:ℝ≥0) = ∅ := by ext s; simp
      rw [← ht,hEmpty,nhdsWithin_empty]
      exact ⟨0,tendsto_bot⟩
    · exact L.leftLim ω t ht⟩
  have hn : ProbabilityTheory.IsCadlag (fun t => -f t) := fun t => by
    obtain ⟨hr,l,hl⟩ := hf t
    exact ⟨hr.neg,-l,hl.neg⟩
  obtain ⟨A,hA⟩ := Kyprianou.Ch01.cadlag_runningSup_bddAbove f hf T
  obtain ⟨B,hB⟩ := Kyprianou.Ch01.cadlag_runningSup_bddAbove (fun t => -f t) hn T
  obtain ⟨n,hn⟩ := exists_nat_gt (|x|+max A B+D T ω)
  refine ⟨n,fun s hs => ?_⟩
  have has : f s ≤ A := hA ⟨s,hs,rfl⟩
  have hbs : -f s ≤ B := hB ⟨s,hs,rfl⟩
  have hD₁ : 0 ≤ D s ω := by
    simpa only [hD.1 ω] using hD.2.1 ω (show (0:ℝ≥0) ≤ s from bot_le)
  have hD₂ : D s ω ≤ D T ω := hD.2.1 ω hs
  have hD₃ := hD₁.trans hD₂
  constructor <;> unfold riskProcess
  · linarith [neg_abs_le x,hbs,le_max_right A B]
  · linarith [le_abs_self x,has,le_max_left A B]

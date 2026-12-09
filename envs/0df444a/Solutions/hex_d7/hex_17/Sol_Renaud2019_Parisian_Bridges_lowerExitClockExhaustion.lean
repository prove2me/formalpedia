-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.lowerExitClockExhaustion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:53:16.483981+00:00
-- url     : https://prove2.me/submissions/bb7b97a6-82e4-47fe-b8ee-06e14fc8557b

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Theorems.hex_3d.hex_4d.Thm_AvramDividend_Classical_chat03_both_named_passage_clocks_measurable
import Mathlib.Topology.Order.MonotoneConvergence

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (c : ℝ) :
    let A := fun n : ℕ => twoSidedExitDownTimeCorrected L (-(x+c+n))
    (∀ n, Measurable (A n)) ∧ (∀ ω, Monotone (fun n => A n ω)) ∧
    ∀ ω (t : ℝ≥0), ∃ n, (t : ℝ≥0∞) < A n ω := by
  dsimp only
  constructor
  · intro n
    exact (chat03_both_named_passage_clocks_measurable L (-(x+c+n)) 0).2
  constructor
  · intro ω i j hij
    unfold twoSidedExitDownTimeCorrected
    apply le_iInf
    intro t
    apply le_iInf
    intro ht
    have hc : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
    exact iInf_le_of_le t (iInf_le_of_le (show L.X t ω < -(x+c+i) by linarith) le_rfl)
  · intro ω t
    let f (s : ℝ≥0) := -L.X s ω
    have hf : ProbabilityTheory.IsCadlag f := fun u => ⟨(L.rightCont ω u).neg,by
      rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ u from bot_le) with hu | hu
      · have hEmpty : Iio (0:ℝ≥0) = ∅ := by ext s; simp
        rw [← hu,hEmpty,nhdsWithin_empty]
        exact ⟨0,tendsto_bot⟩
      · obtain ⟨v,hv⟩ := L.leftLim ω u hu
        exact ⟨-v,hv.neg⟩⟩
    obtain ⟨B,hB⟩ := Kyprianou.Ch01.cadlag_runningSup_bddAbove f hf (t+1)
    obtain ⟨n,hn⟩ := exists_nat_gt (B-x-c)
    refine ⟨n,lt_of_lt_of_le (b := ((t+1 : ℝ≥0) : ℝ≥0∞)) ?_ ?_⟩
    · exact ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right _ zero_lt_one)
    · unfold twoSidedExitDownTimeCorrected
      apply le_iInf
      intro s
      apply le_iInf
      intro hs
      apply ENNReal.coe_le_coe.mpr
      by_contra! h
      have hbs : f s ≤ B := hB ⟨s,h.le,rfl⟩
      dsimp [f] at hbs
      linarith

-- Prove2me | solution 1 for Noba2021.Bridges.classicalCoreExitClockComparison
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:39:49.46449+00:00
-- url     : https://prove2.me/submissions/ef42f447-f49f-4e05-9dc4-3fc1e608dd6f

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021 AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P F)
    (a x : ℝ) (hx : x∈Ioo 0 a) (ω : Ω) (h0 : L.X 0 ω=0) :
    (twoSidedExitUpTimeCorrected L (a-x) ω : WithTop ℝ≥0)=
      firstAbove (fun t w => x+L.X t w) a ω ∧
    (twoSidedExitDownTimeCorrected L (-x) ω : WithTop ℝ≥0)=
      firstBelow (fun t w => x+L.X t w) 0 ω := by
  let U := firstAbove (fun t w => x+L.X t w) a ω
  let D := firstBelow (fun t w => x+L.X t w) 0 ω
  have hp (t : ℝ≥0) (h : a-x<L.X t ω) : 0<t := by
    by_contra! h'
    have hz : t=0 := le_antisymm h' bot_le
    rw [hz,h0] at h
    linarith [hx.2]
  have hm (t : ℝ≥0) (h : L.X t ω< -x) : 0<t := by
    by_contra! h'
    have hz : t=0 := le_antisymm h' bot_le
    rw [hz,h0] at h
    linarith [hx.1]
  constructor
  · change (twoSidedExitUpTimeCorrected L (a-x) ω : ℝ≥0∞)=(U:ℝ≥0∞)
    apply le_antisymm
    · change _ ≤ sInf _
      apply le_sInf
      rintro _ ⟨t,ht,htx,rfl⟩
      exact iInf_le_of_le t (iInf_le_of_le (by linarith : a-x<L.X t ω) le_rfl)
    · apply le_iInf
      intro t
      apply le_iInf
      intro h
      exact sInf_le (show (t:WithTop ℝ≥0)∈{u | ∃ s : ℝ≥0,
        0<s ∧ a<x+L.X s ω ∧ u=(s:WithTop ℝ≥0)} from ⟨t,hp t h,by linarith,rfl⟩)
  · change (twoSidedExitDownTimeCorrected L (-x) ω : ℝ≥0∞)=(D:ℝ≥0∞)
    apply le_antisymm
    · change _ ≤ sInf _
      apply le_sInf
      rintro _ ⟨t,ht,htx,rfl⟩
      exact iInf_le_of_le t (iInf_le_of_le (by linarith : L.X t ω< -x) le_rfl)
    · apply le_iInf
      intro t
      apply le_iInf
      intro h
      exact sInf_le (show (t:WithTop ℝ≥0)∈{u | ∃ s : ℝ≥0,
        0<s ∧ x+L.X s ω<0 ∧ u=(s:WithTop ℝ≥0)} from ⟨t,hm t h,by linarith,rfl⟩)

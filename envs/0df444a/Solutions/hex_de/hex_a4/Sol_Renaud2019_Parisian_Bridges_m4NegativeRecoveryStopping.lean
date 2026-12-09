-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4NegativeRecoveryStopping
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:04:52.839636+00:00
-- url     : https://prove2.me/submissions/eef975f0-3ca7-4f62-bdd6-7a95e0ff9c1a

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_72.hex_da.Thm_AvramDividend_Classical_upperPassage_stopping_rightCont_filtration
import Theorems.hex_01.hex_44.Thm_AvramDividend_Classical_firstUpcrossing_value_eq_threshold
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- The actual negative-start recovery is a usual-filtration stopping
time and its first contact has no positive overshoot. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (x : ℝ) (hx : x ≤ 0) :
    let T := firstUp L x 0
    IsStoppingTime 𝓕 (fun ω => (T ω : WithTop ℝ≥0)) ∧
      ∀ ω, T ω < ⊤ → x+L.X (T ω).toNNReal ω = 0 := by
  let T := firstUp L x 0
  have he : T = twoSidedExitUpTime L (-x) := by
    funext ω
    simp only [T,firstUp,if_pos hx,zero_sub,twoSidedExitUpTimeCorrected,twoSidedExitUpTime]
  have hFrc : 𝓕.rightCont = 𝓕 := by
    ext t
    rw [Filtration.rightCont_eq_of_neBot_nhdsGT,hL.2.1 t,iInf_subtype]
    rfl
  change IsStoppingTime 𝓕 (fun ω => (T ω : WithTop ℝ≥0)) ∧ _
  refine ⟨?_,?_⟩
  · rw [he]
    have H := upperPassage_stopping_rightCont_filtration L (-x)
    have hE := congrArg (fun 𝒢 : Filtration ℝ≥0 mΩ =>
      IsStoppingTime 𝒢 (fun ω => (twoSidedExitUpTime L (-x) ω : WithTop ℝ≥0))) hFrc
    exact hE ▸ H
  · intro ω h
    change x+L.X (T ω).toNNReal ω=0
    have H := firstUpcrossing_value_eq_threshold L (-x) (neg_nonneg.mpr hx) ω (T ω).toNNReal
      (by
        rw [ENNReal.coe_toNNReal h.ne]
        change T ω = _
        rw [he]
        rfl)
    linarith

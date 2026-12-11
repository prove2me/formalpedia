-- Prove2me | solution 1 for Mata2024.Bridges.exitOccupationLeftRightSlopeAgreement
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:52:26.520827+00:00
-- url     : https://prove2.me/submissions/9c1812f4-7ddc-43c6-a3f7-4ec6955e4eaa

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_7f.hex_1c.Thm_Mata2024_Bridges_baseLevyJointVersionAtExpClock
import Theorems.hex_ec.hex_b5.Thm_Mata2024_Bridges_expClockAERestrictedVolume
import Theorems.hex_8a.hex_3f.Thm_Mata2024_Bridges_concaveRightSlopes
import Theorems.hex_34.hex_63.Thm_Mata2024_Bridges_concaveLeftChordAtContinuousRightSlope
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false
noncomputable section

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (q b x C : ℝ) (hq : 0<q) (hx : 0≤x)
    (w : ℝ→ℝ) (hc : ConcaveOn ℝ (Ici 0) w)
    (hB : ∀ x ≥ 0,∀ y ≥ x,0≤w y-w x ∧ w y-w x≤C*(y-x)) :
    exitOccupation M q b x (rightSlope w)=exitOccupation M q b x (leftSlope w) := by
  let f (z : ℝ) := rightSlope w (max 0 z)
  obtain ⟨_,_,hCh,_⟩ := Mata2024.Bridges.concaveRightSlopes w C hc hB
  have hAnti : Antitone f := by
    intro u v huv
    have H := max_le_max_left 0 huv
    rcases H.eq_or_lt with he|hl
    · exact (congrArg (rightSlope w) he).ge
    · exact (hCh _ (le_max_left 0 u) _ hl).1.trans (hCh _ (le_max_left 0 u) _ hl).2
  obtain ⟨V,_,hV,hVN⟩ := Mata2024.Bridges.baseLevyJointVersionAtExpClock M hM q hq
  let B : Set ℝ := {y | ¬ ContinuousAt f y}
  have hC : B.Countable := hAnti.countable_not_continuousAt
  haveI : Countable B := hC.to_subtype
  have hA (y : B) : ∀ᵐ ω ∂P, ∀ᵐ t ∂expMeasure q,x+V (ω,t)≠(y:ℝ) :=
    (hVN ((y:ℝ)-x)).mono (fun ω h => h.mono (fun t ht he => ht (by linarith)))
  have hAll := ae_all_iff.mpr hA
  unfold exitOccupation occupation
  apply integral_congr_ae
  filter_upwards [hAll,hV,hVN (-x)] with ω ho hV hZ
  let Y (t : ℝ≥0) (ω : Ω) := x+M.X t ω
  let T (ω : Ω) := min (firstAbove Y b ω) (firstBelow Y 0 ω)
  have he : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), (∀ y : B,x+V (ω,t)≠(y:ℝ)) ∧ V (ω,t)≠-x :=
    (Mata2024.Bridges.expClockAERestrictedVolume q hq _).mp ((ae_all_iff.mpr ho).and hZ)
  apply integral_congr_ae
  filter_upwards [he] with t ht
  split_ifs with h
  · have H : 0≤Y t.toNNReal ω := by
      by_contra! hneg
      have hP : 0<t.toNNReal := by
        by_contra! hn
        rw [show t.toNNReal=0 from le_antisymm hn bot_le] at hneg
        change x+M.X 0 ω<0 at hneg
        rw [congrFun M.levy.start_zero ω,add_zero] at hneg
        exact hx.not_gt hneg
      have ht₀ : (t.toNNReal:WithTop ℝ≥0) < T ω := h
      exact (ht₀.trans_le (min_le_right _ _)).not_ge (sInf_le ⟨t.toNNReal,hP,hneg,rfl⟩)
    have hpos : 0<Y t.toNNReal ω :=
      lt_of_le_of_ne H (fun he => ht.2 (by rw [hV t]; change 0=x+M.X t.toNNReal ω at he; linarith))
    have hc' : ContinuousAt f (Y t.toNNReal ω) := by
      by_contra hc'
      exact ht.1 ⟨_,hc'⟩ (by rw [hV t])
    rw [(Mata2024.Bridges.concaveLeftChordAtContinuousRightSlope w C hc hB _ hpos hc').2]
  · rfl

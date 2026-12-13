-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvBandRestartScalar
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:19:40.853833+00:00
-- url     : https://prove2.me/submissions/b5d0104c-de96-4e66-a796-928d0a495640

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape
import Theorems.hex_ed.hex_3e.Thm_RefractedLevy2010_Bridges_boundedStopMarkFubini
import Theorems.hex_f8.hex_fb.Thm_RefractedLevy2010_Bridges_bvRefractedTranslatedLowerMark
import Theorems.hex_bc.hex_57.Thm_RefractedLevy2010_Bridges_finiteRuinAtBoundary
import Theorems.hex_27.hex_f3.Thm_RefractedLevy2010_Bridges_refractedStrictPassageStoppingTimes

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 750000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b q a x : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 ≤ q)
    (hb : 0 ≤ b) (hba : b < a) (hbx : b ≤ x) (hxa : x ≤ a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (D : Set ℝ) (hD : MeasurableSet D) (hDsub : D ⊆ Icc 0 b)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) (p : ℝ → ℝ) (R : ℝ)
    (hp : ∀ y ≤ b, p y = W y*R-(∫ s in D,W (y-s))) :
    let A := {ω | lower U b ω < upper U a ω}
    let β := V (x-b)/V (a-b)
    (∫ ω in A, Real.exp (-q*(lower U b ω).toReal)*p (U (lower U b ω).toNNReal ω) ∂P) =
      R*(w W V δ b x 0 - β*w W V δ b a 0) -
        ∫ y in D,w W V δ b x y - β*w W V δ b a y := by
  letI := X.isProbability
  intro A β
  let T := lower U b
  let H := upper U a
  let Y₀ (ω : Ω) := U (T ω).toNNReal ω
  let Y (ω : Ω) := min b (Y₀ ω)
  let E (ω : Ω) := Real.exp (-q*(T ω).toReal)
  have hTs := (Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 b).2
  have hHs := (Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 a).1
  have hA : MeasurableSet A := by
    have he : A = ({ω | T ω ≤ H ω} : Set Ω) \ {ω | T ω = H ω} := by
      ext ω; change T ω < H ω ↔ T ω ≤ H ω ∧ T ω ≠ H ω; exact lt_iff_le_and_ne
    rw [he]
    exact hTs.measurableSpace_le _ ((hTs.measurableSet_le_stopping_time hHs).diff
      (hTs.measurableSet_eq_stopping_time hHs))
  have hTm := hTs.measurable.mono hTs.measurableSpace_le le_rfl
  have hYm : Measurable Y := measurable_const.min (hU.2.1.1.comp
    (hTm.ennreal_toNNReal.prodMk measurable_id))
  have hEm : Measurable E := (measurable_const.mul hTm.ennreal_toReal).exp
  have hB (ω : Ω) : 0 ≤ E ω ∧ E ω ≤ 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) ENNReal.toReal_nonneg)⟩
  obtain ⟨hWm,hWmon,hWn⟩ := Bridges.classicalScaleGlobalShape W hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1
  have hClip : Y =ᵐ[P.restrict A] Y₀ := by
    filter_upwards [ae_restrict_mem hA (μ := P),
      ae_mono Measure.restrict_le_self hU.2.2] with ω hw he
    have h0 : U 0 ω = x := by simpa [X.X_zero] using he 0
    have hFin : T ω < ⊤ := (show T ω < H ω from hw).trans_le le_top
    have ht := (Bridges.finiteRuinAtBoundary (fun t ω => U t ω-b) ω
      (fun t => (hU.2.1.2.1 ω t).sub continuousWithinAt_const) (sub_nonneg.mpr (h0 ▸ hbx))
      (T ω).toNNReal (by simpa only [T,lower,sub_neg] using (ENNReal.coe_toNNReal hFin.ne).symm)).1
    exact min_eq_right (sub_nonpos.mp ht)
  have hM (y : ℝ) (hy : y ≤ b) : (∫ ω in A,E ω*W (Y ω-y) ∂P) =
      w W V δ b x y - β*w W V δ b a y := by
    have hExp := Bridges.bvRefractedTranslatedLowerMark X hcomplete δ b q a x y hδ hBV
      hq hy hbx hxa hba W V hW hV U hU
    rw [← hExp, ← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards [hU.2.2] with ω he
    by_cases hw : ω ∈ A
    · have h0 : U 0 ω = x := by simpa [X.X_zero] using he 0
      have hFin : T ω < ⊤ := (show T ω < H ω from hw).trans_le le_top
      have ht := (Bridges.finiteRuinAtBoundary (fun t ω => U t ω-b) ω
        (fun t => (hU.2.1.2.1 ω t).sub continuousWithinAt_const) (sub_nonneg.mpr (h0 ▸ hbx))
        (T ω).toNNReal (by simpa only [T,lower,sub_neg] using (ENNReal.coe_toNNReal hFin.ne).symm)).1
      have hEq : Y ω = Y₀ ω := min_eq_right (sub_nonpos.mp ht)
      rw [indicator_of_mem hw,hEq]
      split_ifs with H
      · rfl
      · exact False.elim (H hw)
    · rw [indicator_of_notMem hw]
      split_ifs with H
      · exact False.elim (hw H)
      · rfl
  have hMp0 : (∫ ω in A,E ω*W (Y ω) ∂P) = w W V δ b x 0 - β*w W V δ b a 0 := by
    simpa only [sub_zero] using hM 0 hb
  have hMi : (∫ y in D, ∫ ω in A,E ω*W (Y ω-y) ∂P) =
      ∫ y in D,w W V δ b x y - β*w W V δ b a y := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hD (μ := volume)] with y hy
    exact hM y (hDsub hy).2
  have hP : (∫ ω in A,E ω*p (Y₀ ω) ∂P) = ∫ ω in A,E ω*p (Y ω) ∂P := by
    apply integral_congr_ae
    filter_upwards [hClip] with ω hw
    rw [hw]
  change (∫ ω in A,E ω*p (Y₀ ω) ∂P) = _
  rw [hP,Bridges.boundedStopMarkFubini P D hD ((measure_mono hDsub).trans_lt measure_Icc_lt_top)
    (fun _ hy => (hDsub hy).1) A hA E Y (fun ω => p (Y ω)) hEm hYm W hWm hWmon hWn R b
    (fun ω _ => hB ω) (fun _ _ => min_le_left _ _) (fun ω _ => by
      rw [hp _ (min_le_left _ _)]; ring),hMp0,hMi]

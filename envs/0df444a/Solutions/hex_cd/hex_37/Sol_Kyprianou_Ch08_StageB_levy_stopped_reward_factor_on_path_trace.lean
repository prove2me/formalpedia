-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.levy_stopped_reward_factor_on_path_trace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:32:06.139764+00:00
-- url     : https://prove2.me/submissions/44a72a92-ac6c-4bb1-a74d-11e4eb55d117

import Theorems.hex_fe.hex_76.Thm_Kyprianou_Ch05_levyStoppedStateFutureProductV1
import Theorems.hex_f5.hex_2b.Thm_Kyprianou_Ch08_StageB_shifted_future_trace_product_lift
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (v : Ω → WithTop ℝ≥0) (hv : IsStoppingTime F v)
    (H : Ω → ℝ≥0∞) (hH : Measurable[hv.measurableSpace] H)
    (hzero : ∀ w, v w = ⊤ → H w = 0)
    (S : Set (ℝ≥0 → ℝ)) (Z Y : Ω → S) (hZ : Measurable Z) (hY : Measurable Y)
    (hz : ∀ᵐ w ∂P, ∀ t, (Z w : ℝ≥0 → ℝ) t = X t w)
    (hy : ∀ᵐ w ∂P, ∀ t, (Y w : ℝ≥0 → ℝ) t =
      X ((v w).untopD 0 + t) w - X ((v w).untopD 0) w)
    (R : S → ℝ≥0∞) (hR : Measurable R) :
    (∫⁻ w, H w * R (Y w) ∂P) =
      (∫⁻ w, H w ∂P) * ∫⁻ w, R (Z w) ∂P := by
  let E := {w | v w ≠ ⊤}
  let μ := P.restrict E
  let r (w : Ω) := (v w).untopD (0 : ℝ≥0)
  have hE : MeasurableSet E := hv.measurable' ((measurableSet_singleton (⊤ : WithTop ℝ≥0)).compl)
  have hHg : Measurable H := hH.mono hv.measurableSpace_le le_rfl
  have hr (w : Ω) (hne : v w ≠ ⊤) : v w = (r w : WithTop ℝ≥0) := by
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
    unfold r
    rw [← ht] <;> rfl
  have hM := Kyprianou.Ch05.levyStoppedStateFutureProductV1 P F X hX hF v hv r hr H hH
  have hPair := (ae_restrict_of_ae (μ := P) (s := E) hy).mono fun w hw =>
    show (H w, fun t => X (r w+t) w - X (r w) w) = (H w, (Y w : ℝ≥0 → ℝ)) from
      Prod.ext rfl (funext fun t => (hw t).symm)
  have hRaw : Measure.map (fun w => (H w, (Y w : ℝ≥0 → ℝ))) μ =
      (Measure.map H μ).prod (Measure.map (fun w => (Z w : ℝ≥0 → ℝ)) P) := by
    change Measure.map (fun w => (H w, fun t => X (r w+t) w - X (r w) w)) μ =
      (Measure.map H μ).prod (Measure.map (fun w t => X t w) P) at hM
    rw [Measure.map_congr hPair, Measure.map_congr (hz.mono fun w hw =>
      show (fun t => X t w) = (Z w : ℝ≥0 → ℝ) from funext fun t => (hw t).symm)] at hM
    exact hM
  have hTrace := shifted_future_trace_product_lift μ P H Y Z hHg hY hZ hRaw
  let G := fun p : ℝ≥0∞ × S => p.1 * R p.2
  have hG : Measurable G := measurable_fst.mul (hR.comp measurable_snd)
  have hFactor : (∫⁻ w, H w * R (Y w) ∂μ) =
      (∫⁻ w, H w ∂μ) * ∫⁻ w, R (Z w) ∂P := by
    calc
      _ = ∫⁻ p, G p ∂Measure.map (fun w => (H w, Y w)) μ :=
        (lintegral_map hG (hHg.prodMk hY)).symm
      _ = (∫⁻ h, h ∂Measure.map H μ) * ∫⁻ p, R p ∂Measure.map Z P := by
        rw [hTrace]
        exact lintegral_prod_mul measurable_id.aemeasurable hR.aemeasurable
      _ = _ := by rw [lintegral_map (f := fun x : ℝ≥0∞ => x) measurable_id hHg, lintegral_map hR hZ]
  have hiH : E.indicator H = H := by
    funext w
    by_cases hw : v w = ⊤ <;> simp [E, Set.indicator, hw, hzero]
  have hiF : E.indicator (fun w => H w * R (Y w)) = (fun w => H w * R (Y w)) := by
    funext w
    by_cases hw : v w = ⊤ <;> simp [E, Set.indicator, hw, hzero]
  simpa only [μ, ← lintegral_indicator hE, hiH, hiF] using hFactor

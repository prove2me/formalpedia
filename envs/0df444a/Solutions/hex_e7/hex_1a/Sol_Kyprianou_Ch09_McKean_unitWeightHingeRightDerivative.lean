-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.unitWeightHingeRightDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:25:35.292717+00:00
-- url     : https://prove2.me/submissions/d97d0f94-0569-452e-b993-dae15dc6393c

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false

/-- Differentiating an average of positive parts from above at unit strike:
the atom at weight one is exactly the jump from the left derivative. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → ℝ)
    (hA : AEMeasurable A μ) (hRange : ∀ᵐ ω ∂μ, 0 ≤ A ω ∧ A ω ≤ 1) :
    HasDerivWithinAt (fun y : ℝ => ∫ ω, max (1 - y * A ω) 0 ∂μ)
      (-(∫ ω, A ω ∂μ) + (μ {ω | A ω = 1}).toReal) (Set.Ici 1) 1 := by
  let G := fun (y : ℝ) (ω : Ω) => max (1 - y * A ω) 0
  let D := fun (y : ℝ) (ω : Ω) => (G y ω - G 1 ω) / (y - 1)
  let F := fun ω => if A ω = 1 then 0 else -A ω
  have hGMeas (y : ℝ) : AEMeasurable (G y) μ :=
    ((aemeasurable_const.sub (aemeasurable_const.mul hA)).max aemeasurable_const)
  have hAI : Integrable A μ := by
    apply (integrable_const (1 : ℝ)).mono' hA.aestronglyMeasurable
    filter_upwards [hRange] with ω hω
    simpa [Real.norm_eq_abs, abs_of_nonneg hω.1] using hω.2
  have hGI (y : ℝ) (hy : 1 ≤ y) : Integrable (G y) μ := by
    apply (integrable_const (1 : ℝ)).mono' (hGMeas y).aestronglyMeasurable
    filter_upwards [hRange] with ω hω
    exact (by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [mul_nonneg (zero_le_one.trans hy) hω.1]) zero_le_one :
      ‖G y ω‖ ≤ 1)
  have hG1 (ω : Ω) (hω : A ω ≤ 1) : G 1 ω = 1 - A ω := by
    simpa only [G, one_mul] using max_eq_left (sub_nonneg.mpr hω)
  have hsplit : (Set.Ici (1 : ℝ) \ {1}) = Set.Ioi 1 := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
    exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2), fun h => ⟨h.le, h.ne'⟩⟩
  have hevent : ∀ᶠ y : ℝ in 𝓝[Set.Ioi 1] 1, 1 < y := self_mem_nhdsWithin
  have hD : Tendsto (fun y => ∫ ω, D y ω ∂μ) (𝓝[Set.Ioi 1] 1)
      (𝓝 (∫ ω, F ω ∂μ)) := by
    apply tendsto_integral_filter_of_norm_le_const
    · exact Filter.Eventually.of_forall (fun y =>
        (((hGMeas y).sub (hGMeas 1)).div aemeasurable_const).aestronglyMeasurable)
    · refine ⟨1, ?_⟩
      filter_upwards [hevent] with y hy
      filter_upwards [hRange] with ω hω
      have hpos : 0 < y - 1 := sub_pos.mpr hy
      have hmono : G y ω ≤ G 1 ω := by
        change max (1 - y * A ω) 0 ≤ max (1 - 1 * A ω) 0
        exact max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_right hy.le hω.1) _) le_rfl
      have hnonpos : D y ω ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmono) hpos.le
      have hleft : -A ω ≤ D y ω := by
        apply (le_div_iff₀ hpos).2
        rw [hG1 ω hω.2]
        have h := le_max_left (1 - y * A ω) 0
        change 1 - y * A ω ≤ G y ω at h
        linarith
      rw [Real.norm_eq_abs, abs_of_nonpos hnonpos]
      linarith [hω.2]
    · filter_upwards [hRange] with ω hω
      by_cases hEq : A ω = 1
      · have he : (fun y => D y ω) =ᶠ[𝓝[Set.Ioi 1] 1] (fun _ => (0 : ℝ)) := by
          filter_upwards [hevent] with y hy
          have hny : 1 - y ≤ 0 := by linarith
          simp [D, G, hEq, max_eq_right hny]
        simpa [F, hEq] using (tendsto_const_nhds.congr' he.symm :
          Tendsto (fun y => D y ω) (𝓝[Set.Ioi 1] 1) (𝓝 0))
      · have hlt : A ω < 1 := lt_of_le_of_ne hω.2 hEq
        have hOpen : IsOpen {y : ℝ | 0 < 1 - y * A ω} :=
          isOpen_lt continuous_const (continuous_const.sub (continuous_id.mul continuous_const))
        have hn : ∀ᶠ y : ℝ in 𝓝[Set.Ioi 1] 1, 0 < 1 - y * A ω :=
          nhdsWithin_le_nhds (hOpen.mem_nhds
            (show 0 < 1 - 1 * A ω by simpa using sub_pos.mpr hlt))
        have he : (fun y => D y ω) =ᶠ[𝓝[Set.Ioi 1] 1] (fun _ => -A ω) := by
          filter_upwards [hevent, hn] with y hy hnum
          have hnum' : G y ω = 1 - y * A ω := max_eq_left hnum.le
          unfold D
          rw [hnum', hG1 ω hω.2]
          field_simp [sub_ne_zero.mpr (ne_of_gt hy)]
          ring
        simpa [F, hEq] using (tendsto_const_nhds.congr' he.symm :
          Tendsto (fun y => D y ω) (𝓝[Set.Ioi 1] 1) (𝓝 (-A ω)))
  let s := {ω | A ω = 1}
  have hs : NullMeasurableSet s μ :=
    hA.nullMeasurableSet_preimage (measurableSet_singleton (1 : ℝ))
  have hIndicator : Integrable (s.indicator (fun _ : Ω => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator₀ hs
  have hF : (∫ ω, F ω ∂μ) = -(∫ ω, A ω ∂μ) + (μ s).toReal := by
    calc
      (∫ ω, F ω ∂μ) = ∫ ω, (-A ω + s.indicator (fun _ => (1 : ℝ)) ω) ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun ω => by
          by_cases h : A ω = 1 <;> simp [F, s, Set.indicator, h]
      _ = _ := by
        have hNeg : Integrable (fun ω => -A ω) μ := hAI.neg
        rw [integral_add hNeg hIndicator, integral_neg, integral_indicator₀ hs]
        simp [Measure.real_def]
  rw [hF] at hD
  rw [hasDerivWithinAt_iff_tendsto_slope, hsplit]
  apply hD.congr'
  filter_upwards [hevent] with y hy
  rw [slope_def_field]
  change (∫ ω, D y ω ∂μ) = ((∫ ω, G y ω ∂μ) - ∫ ω, G 1 ω ∂μ) / (y - 1)
  simp_rw [D, div_eq_mul_inv]
  rw [integral_mul_const, integral_sub (hGI y hy.le) (hGI 1 le_rfl)]

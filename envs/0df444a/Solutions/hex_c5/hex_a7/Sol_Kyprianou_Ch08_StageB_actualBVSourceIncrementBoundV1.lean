-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.actualBVSourceIncrementBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:46:26.137517+00:00
-- url     : https://prove2.me/submissions/a25387d4-aa5e-4e32-b567-e93a14268f8e

import Mathlib.Tactic.FieldSimp
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_97.hex_04.Thm_Kyprianou_Ch08_StageB_source_filtered_avram_exact_triplet
import Theorems.hex_99.hex_13.Thm_Kyprianou_Ch08_StageB_source_result81_law_positive_mgf
import Theorems.hex_18.hex_8c.Thm_AvramDividend_Classical_avram_p3_bv_original_source_drift_upper_raw_jump
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure) :
    ∀ᵐ w ∂P, ∀ s t : ℝ≥0, s ≤ t →
      D.X t w - D.X s w ≤
      ((t : ℝ) - (s : ℝ)) * bvDrift (-D.triplet.drift) D.triplet.levyMeasure := by
  let ψ := tripletLaplace (-D.triplet.drift) D.gaussianCoefficient D.triplet.levyMeasure
  have hψ : IsLaplaceExponent (D.toData P) ψ := by
    intro β t hβ ht
    obtain ⟨hi,he⟩ := source_result81_law_positive_mgf Ω P D t β hβ
    refine ⟨hi,?_⟩
    change ψ β = Real.log (∫ w, Real.exp (β*D.X t w) ∂P)/(t : ℝ)
    rw [he,Real.log_exp]
    change ψ β = ((t : ℝ)*ψ β)/(t : ℝ)
    field_simp [show (t : ℝ) ≠ 0 by exact_mod_cast ht.ne']
  obtain ⟨F,A,hA,hc,hσ,hν,_⟩ := source_filtered_avram_exact_triplet P D ψ hψ
  have hBV' : A.BoundedVariation := by
    unfold AvramDividend.Classical.SpectrallyNegativeLevy.BoundedVariation
    rw [hσ,hν]
    exact hBV
  have hd : A.drift = bvDrift (-D.triplet.drift) D.triplet.levyMeasure := by
    unfold AvramDividend.Classical.SpectrallyNegativeLevy.drift bvDrift
    rw [hc,hν,neg_neg]
  filter_upwards [hA,AvramDividend.Classical.avram_p3_bv_original_source_drift_upper_raw_jump A hBV']
    with w hw hCap
  intro s t hst
  have hSum : 0 ≤ ∑' u : ℝ≥0, if s < u ∧ u ≤ t then
      Function.leftLim (fun z : ℝ≥0 => A.X z w) u - A.X u w else 0 := by
    apply tsum_nonneg
    intro u
    split_ifs with hu
    · obtain ⟨l,hl⟩ := A.leftLim w u (zero_le.trans_lt hu.1)
      have h := tendsto_leftLim_of_tendsto ⟨l,hl⟩
      exact sub_nonneg.mpr (A.noPosJumps w u _ (zero_le.trans_lt hu.1) h)
    · exact le_rfl
  rw [← hw t,← hw s,← hd]
  exact (le_add_of_nonneg_right hSum).trans (hCap s t hst)

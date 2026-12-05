-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_normalized_ladder_drift_gaussian_half
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:48:51.71805+00:00
-- url     : https://prove2.me/submissions/6f88e936-098f-46ad-beac-b71cf8be222b

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Theorems.hex_97.hex_04.Thm_Kyprianou_Ch08_StageB_source_filtered_avram_exact_triplet
import Theorems.hex_01.hex_7d.Thm_AvramDividend_Classical_levy_psi_quadratic_gaussian_limit_ws01f
import Theorems.hex_91.hex_1d.Thm_Kyprianou_Ch05_killedLaplaceExponentSlopeLimitV1

set_option autoImplicit false
open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch05

/-- Once the actual descending exponent is identified up to positive
local-time scale, its drift has the same scale. The scale cancels out of
the quotient used in the creeping transform. -/
theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (η d c : ℝ) (ν : Measure ℝ) (K : ℝ → ℝ)
    (hc : 0 < c) (hK : IsKilledLaplaceTriplet η d ν K)
    (hNorm : ∀ β : ℝ, Phi ψ 0 < β →
      K β = c * (ψ β / (β - Phi ψ 0))) :
    d = c * (D.gaussianCoefficient ^ 2 / 2) ∧
    ∀ β : ℝ, Phi ψ 0 < β →
      d / K β = (D.gaussianCoefficient ^ 2 / 2) * ((β - Phi ψ 0) / ψ β) := by
  obtain ⟨F, A, _, _, hσ, _, hAψ⟩ := source_filtered_avram_exact_triplet P D ψ hψ
  let S : ℕ → ℝ := fun n => (n : ℝ) + 1
  let Φ := Phi ψ 0
  let v := D.gaussianCoefficient ^ 2 / 2
  have hs : Tendsto S atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hSpos (n : ℕ) : 0 < S n := by dsimp [S]; positivity
  have hψlim : Tendsto (fun n => ψ (S n) / (S n)^2) atTop (𝓝 v) := by
    have h := AvramDividend.Classical.levy_psi_quadratic_gaussian_limit_ws01f A
    rw [hσ] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change A.ψ (S n) / (S n)^2 = ψ (S n) / (S n)^2
    rw [hAψ (S n) (hSpos n).le]
  have hφlim : Tendsto (fun n => Φ / S n) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hs).const_mul Φ
    change Tendsto (fun n => Φ * (S n)⁻¹) atTop (𝓝 (Φ * 0)) at h
    simpa only [div_eq_mul_inv, mul_zero] using h
  have hDen : Tendsto (fun n => 1 - Φ / S n) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hφlim
  have hNum : Tendsto (fun n => c * ((ψ (S n) / (S n)^2) / (1 - Φ / S n)))
      atTop (𝓝 (c * v)) := by
    have h := (hψlim.div hDen one_ne_zero).const_mul c
    change Tendsto (fun n => c * ((ψ (S n) / (S n)^2) / (1 - Φ / S n)))
      atTop (𝓝 (c * (v / 1))) at h
    simpa only [div_one] using h
  have hLimit : Tendsto (fun n => K (S n) / S n) atTop (𝓝 (c * v)) := by
    refine hNum.congr' ?_
    filter_upwards [hs.eventually (eventually_gt_atTop Φ)] with n hn
    have hS0 := (hSpos n).ne'
    have hsub0 := (sub_pos.mpr hn).ne'
    have he : 1 - Φ / S n = (S n - Φ) / S n := by rw [sub_div, div_self hS0]
    have hh := hNorm (S n) hn
    change K (S n) = c * (ψ (S n) / (S n - Φ)) at hh
    rw [he, hh]
    field_simp [hS0, hsub0]
  have hd : d = c * v := tendsto_nhds_unique
    ((killedLaplaceExponentSlopeLimitV1 η d ν K hK).comp hs) hLimit
  refine ⟨hd, ?_⟩
  intro β hβ
  rw [hd, hNorm β hβ]
  change c * v / (c * (ψ β / (β - Φ))) = v * ((β - Φ) / ψ β)
  by_cases h0 : ψ β = 0
  · simp [h0]
  · field_simp [hc.ne', h0, (sub_pos.mpr hβ).ne']

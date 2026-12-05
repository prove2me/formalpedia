-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_spectrally_negative_real_levy_version
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:28:38.689532+00:00
-- url     : https://prove2.me/submissions/f14573e3-6ffe-4d5b-9f86-e35a1fedf9a6

import Definitions.hex_74.hex_95.Def_Kyprianou_Ch08_Exercise86_v3
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_32.hex_53.Thm_ProbabilityTheory_integrable_levyCompensatedIntegrand

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch06
set_option autoImplicit false

open Kyprianou.Ch08.StageB

/-- The measurable Chapter 6 representative has the same paths outside one
null set and exactly the triplet carried by the Chapter 8 source. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ) :
    ∃ X : ℝ≥0 → Ω → ℝ,
      (∀ᵐ ω ∂P, ∀ t, X t ω = D.X t ω) ∧
      IsRealLevyProcess P X ∧
      IsLevyKhintchineTriplet P X D.triplet.drift
        D.triplet.gaussianVariance D.triplet.levyMeasure := by
  obtain ⟨F, A, hp, _⟩ := source_result81_filtered_avram_model Ω P D ψ hψ
  have hm (t : ℝ≥0) : Measurable (A.X t) := A.adapted.measurable
  refine ⟨A.X, hp, ⟨hm, ae_of_all P A.X_zero, ?_, ?_, ?_⟩, ?_⟩
  · intro s t
    have H := A.stationaryIncrements s (s + t) (le_add_of_nonneg_right (by positivity))
    simpa only [add_tsub_cancel_left] using H.map_eq
  · intro n times ht B hB
    have h0 := D.levy.indep_increments n times ht.monotone
    have he (i : Fin n) :
        increment D.X (times i.castSucc) (times i.succ) =ᵐ[P]
          increment A.X (times i.castSucc) (times i.succ) := by
      filter_upwards [hp] with ω hω
      simp only [increment, hω]
    have hi := h0.congr he
    have hh := hi.measure_inter_preimage_eq_mul Finset.univ (sets := B)
      (fun i _ => hB i)
    have hset :
        {ω | ∀ i : Fin n, A.X (times i.succ) ω - A.X (times i.castSucc) ω ∈ B i} =
          ⋂ i ∈ (Finset.univ : Finset (Fin n)),
            increment A.X (times i.castSucc) (times i.succ) ⁻¹' B i := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter, Finset.mem_univ, mem_preimage, increment,
        forall_const]
    rw [hset]
    exact hh
  · exact ae_of_all P fun ω t => ⟨A.rightCont ω t, by
      by_cases ht : t = 0
      · exact Or.inl ht
      · exact Or.inr (A.leftLim ω t (pos_iff_ne_zero.mpr ht))⟩
  · let T := D.triplet
    have ht (ξ z : ℝ) :
        ((z : ℂ) * (ξ : ℂ) * Complex.I) =
          Complex.I * (↑(ξ * z) : ℂ) := by
      push_cast
      ring
    have hkernel (ξ : ℝ) : levyCompensatedIntegrand ξ =
        (fun z : ℝ => Complex.exp (Complex.I * (↑(ξ * z) : ℂ)) - 1 -
          (if |z| < 1 then Complex.I * (↑(ξ * z) : ℂ) else 0)) := by
      funext z
      by_cases hz : |z| < 1 <;> simp [levyCompensatedIntegrand, hz, ht]
    refine ⟨T.levyMeasure_isLevyMeasure.1, T.levyMeasure_isLevyMeasure.2, ?_, ?_⟩
    · intro ξ
      rw [← hkernel]
      exact integrable_levyCompensatedIntegrand T.levyMeasure_isLevyMeasure ξ
    · intro t ξ
      have ha : A.X t =ᵐ[P] D.X t := by filter_upwards [hp] with ω hω using hω t
      have he : (∫ ω, Complex.exp (Complex.I * (↑(ξ * A.X t ω) : ℂ)) ∂P) =
          charFun (P.map (A.X t)) ξ := by
        rw [charFun_apply_real, integral_map (hm t).aemeasurable (by fun_prop)]
        apply integral_congr_ae
        exact ae_of_all P fun ω => congrArg Complex.exp (by push_cast; ring)
      rw [he, Measure.map_congr ha]
      simpa only [Kyprianou.Ch01.levyTripleExponent, hkernel] using D.characteristic t ξ

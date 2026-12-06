-- Prove2me | solution 1 for Kyprianou.Ch09.sourceSpectrallyNegativeModelToChapterEightV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T03:23:35.002719+00:00
-- url     : https://prove2.me/submissions/d0cdc09c-4e1c-48fd-a96f-ddc7c1b78eb5

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_42.hex_f0.Thm_Kyprianou_Ch06_WorkerA_publishedLevyToChapterSixSource
import Theorems.hex_04.hex_47.Thm_Kyprianou_Ch06_WorkerA_realLevyTripletExists
import Theorems.hex_3c.hex_20.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge
import Theorems.hex_5b.hex_d4.Thm_Kyprianou_Ch09_sourceJointEverywhereCadlagModificationV1
import Theorems.hex_08.hex_37.Thm_Kyprianou_Ch09_sourceNoPositiveJumpsGivesNegativeTripletV1
import Mathlib.Analysis.SpecialFunctions.Sqrt

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The Chapter 8 actual spectrally negative model can be recovered from
the original Chapter 9 paths, with no bounded-variation assumption. -/
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ)
    (ψ : ℝ → ℝ) (hX : Kyprianou.Ch09.B1.SourceModel P X F)
    (hSN : Kyprianou.Ch09.B1.HasNoPositiveJumps P X)
    (hψ : Kyprianou.Ch09.B1.HasLaplaceExponent P X ψ)
    (hNA : ¬ (∀ᵐ w ∂P, Antitone (fun t : ℝ≥0 => X t w))) :
    ∃ D : Kyprianou.Ch08.SpectrallyNegativeModel Ω P,
      D.X = X ∧
      Kyprianou.Ch08.IsLaplaceExponent (Kyprianou.Ch08.SpectrallyNegativeModel.toData P D) ψ := by
  let bridge (Y : ℝ≥0 → Ω → ℝ) (hY : LevyFoundations.IsLevyProcess Y P) :
      ProbabilityTheory.IsLevyProcess Y P :=
    Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge P Y hY
  obtain ⟨U,hU,hEq,hCad,hm⟩ :=
    Kyprianou.Ch09.sourceJointEverywhereCadlagModificationV1 P X hX.1
  have hmU (t : ℝ≥0) : Measurable (U t) :=
    hm.comp (measurable_const.prodMk measurable_id)
  have hUR := Kyprianou.Ch06.WorkerA.publishedLevyToChapterSixSource P U (bridge U hU) hmU
  obtain ⟨b,v,ν,hT⟩ := Kyprianou.Ch06.WorkerA.realLevyTripletExists P U hUR
  have hUSN : ∀ᵐ w ∂P, ∀ t : ℝ≥0, 0 < t →
      ∀ l : ℝ, Tendsto (fun s => U s w) (𝓝[<] t) (𝓝 l) → U t w ≤ l := by
    filter_upwards [hEq,hSN] with w hw hj
    intro t ht l hl
    rw [funext hw] at hl
    rw [hw t]
    exact hj t ht l hl
  have hNeg := Kyprianou.Ch09.sourceNoPositiveJumpsGivesNegativeTripletV1
    P U b v ν hUR hT hCad hm hUSN
  have hν : IsLevyMeasure ν := ⟨hT.1,hT.2.1⟩
  let T : LevyKhintchineTriple := ⟨b,v,ν,hν⟩
  have hcU (t : ℝ≥0) (ξ : ℝ) : charFun (P.map (U t)) ξ =
      Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent T ξ) := by
    rw [charFun_apply_real, integral_map (hmU t).aemeasurable (by fun_prop)]
    have h1 (x : ℝ) : (ξ : ℂ) * (x : ℂ) * Complex.I =
        Complex.I * (↑(ξ * x) : ℂ) := by
      push_cast
      ring
    have h2 (x : ℝ) : ProbabilityTheory.levyCompensatedIntegrand ξ x =
        Complex.exp (Complex.I * (↑(ξ * x) : ℂ)) - 1 -
          (if |x| < 1 then Complex.I * (↑(ξ * x) : ℂ) else 0) := by
      have hArg : (x : ℂ) * (ξ : ℂ) * Complex.I =
          Complex.I * (↑(ξ * x) : ℂ) := by
        push_cast
        ring
      unfold ProbabilityTheory.levyCompensatedIntegrand
      rw [hArg]
      split_ifs <;> simp
    simp_rw [h1, Kyprianou.Ch01.levyTripleExponent, h2]
    exact hT.2.2.2 t ξ
  have hcX (t : ℝ≥0) (ξ : ℝ) : charFun (P.map (X t)) ξ =
      Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent T ξ) := by
    have hmapeq : P.map (U t) = P.map (X t) :=
      Measure.map_congr (hEq.mono (fun w hw => hw t))
    rw [←hmapeq]
    exact hcU t ξ
  let D : Kyprianou.Ch08.SpectrallyNegativeModel Ω P := {
    X := X
    levy := bridge X hX.1
    triplet := T
    characteristic := hcX
    negativeJumps := hNeg
    gaussianCoefficient := Real.sqrt (v : ℝ)
    gaussianNonnegative := Real.sqrt_nonneg _
    gaussianVarianceMatch := Real.sq_sqrt v.coe_nonneg
    excludesNegativeSubordinator := hNA
  }
  refine ⟨D,rfl,?_⟩
  intro θ t hθ ht
  refine ⟨(hψ θ hθ t).1,?_⟩
  change ψ θ = Real.log (∫ w, Real.exp (θ * X t w) ∂P) / (t : ℝ)
  rw [(hψ θ hθ t).2,Real.log_exp]
  exact (eq_div_iff (ne_of_gt (show 0 < (t : ℝ) from ht))).2 (mul_comm _ _)

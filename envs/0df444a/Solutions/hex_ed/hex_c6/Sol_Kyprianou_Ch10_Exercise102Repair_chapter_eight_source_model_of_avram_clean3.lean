-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.chapter_eight_source_model_of_avram_clean3
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T19:51:59.024843+00:00
-- url     : https://prove2.me/submissions/98aee4cd-90c7-4cfa-810a-18753417b207

--
-- CLEAN RE-PUBLICATION, THIRD GENERATION (campaign round 59, route B6b).
-- Second generation card : Kyprianou.Ch10.Exercise102Repair.chapter_eight_source_model_of_avram_clean2
-- Original card          : Kyprianou.Ch10.Exercise102Repair.chapter_eight_source_model_of_avram_clean
-- Original proof         : submission 3c403d08-42f4-4610-8088-bb648839e49e by WillR (see the second-generation card)
-- Same statement, same mathematics.  Two changes only:
--   (1) this card and its ancestors name the third generation, so that the
--       second-generation decomposition rows are not reproduced;
--   (2) the published preamble no longer names the ORIGINAL module of the
--       chapter-4 exercise45KLS driver.  It names the clean twin
--       (Kyprianou.Ch04.exercise45KLSCanonicalUniformDriverV1_clean), which is the
--       driver the proof actually uses.  The original carried the
--       false-as-typed children in its historical decomposition rows.
-- Attribution: the proof above is the work of WillR.
--

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_42.hex_f0.Thm_Kyprianou_Ch06_WorkerA_publishedLevyToChapterSixSource
import Theorems.hex_04.hex_47.Thm_Kyprianou_Ch06_WorkerA_realLevyTripletExists
import Theorems.hex_ba.hex_b4.Thm_Kyprianou_Ch09_sourceNoPositiveJumpsGivesNegativeTripletV1_clean3
import Mathlib.Analysis.SpecialFunctions.Sqrt

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology ENNReal
set_option autoImplicit false


theorem solution {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (L : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (hLevy : ProbabilityTheory.IsLevyProcess L.X P)
    (hJ : Measurable (fun p : ℝ≥0 × Ω => L.X p.1 p.2))
    (hNA : ¬ ∀ᵐ w ∂P, Antitone (fun t : ℝ≥0 => L.X t w))
    (ψ : ℝ → ℝ) (hψ : ∀ θ : ℝ, 0 ≤ θ → ψ θ = L.ψ θ) :
    ∃ D : Kyprianou.Ch08.SpectrallyNegativeModel Ω P,
      D.X = L.X ∧
      Kyprianou.Ch08.IsLaplaceExponent (Kyprianou.Ch08.SpectrallyNegativeModel.toData P D) ψ := by
  have hCad (w : Ω) (t : ℝ≥0) : ProbabilityTheory.IsCadlagAt (fun s => L.X s w) t := by
    refine ⟨L.rightCont w t, ?_⟩
    rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with ht|ht
    · subst t
      refine ⟨0, ?_⟩
      have hIio : Iio (0 : ℝ≥0) = ∅ := Set.Iio_eq_empty_iff.mpr isMin_bot
      rw [hIio, nhdsWithin_empty]
      exact tendsto_bot
    · exact L.leftLim w t ht
  have hR := Kyprianou.Ch06.WorkerA.publishedLevyToChapterSixSource P L.X hLevy
    (fun _ => L.adapted.measurable)
  obtain ⟨b,v,ν,hT⟩ := Kyprianou.Ch06.WorkerA.realLevyTripletExists P L.X hR
  have hNeg := Kyprianou.Ch09.sourceNoPositiveJumpsGivesNegativeTripletV1_clean3
    P L.X b v ν hR hT hCad hJ (Eventually.of_forall fun w t ht l hl => L.noPosJumps w t l ht hl)
  have hν : IsLevyMeasure ν := ⟨hT.1,hT.2.1⟩
  let T : LevyKhintchineTriple := ⟨b,v,ν,hν⟩
  have hc (t : ℝ≥0) (ξ : ℝ) : charFun (P.map (L.X t)) ξ =
      Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent T ξ) := by
    rw [charFun_apply_real, integral_map (L.adapted.measurable (i := t)).aemeasurable (by fun_prop)]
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
  let D : Kyprianou.Ch08.SpectrallyNegativeModel Ω P := {
    X := L.X
    levy := hLevy
    triplet := T
    characteristic := hc
    negativeJumps := hNeg
    gaussianCoefficient := Real.sqrt (v : ℝ)
    gaussianNonnegative := Real.sqrt_nonneg _
    gaussianVarianceMatch := Real.sq_sqrt v.coe_nonneg
    excludesNegativeSubordinator := hNA
  }
  refine ⟨D,rfl,?_⟩
  intro θ t hθ ht
  refine ⟨(L.laplace t θ hθ).1,?_⟩
  change ψ θ = Real.log (∫ w, Real.exp (θ * L.X t w) ∂P) / (t : ℝ)
  rw [(L.laplace t θ hθ).2,Real.log_exp,hψ θ hθ]
  exact (eq_div_iff (ne_of_gt (show 0 < (t : ℝ) from ht))).2 (mul_comm _ _)

-- Prove2me | solution 1 for Kyprianou.Ch05.predictableCompensationFiniteBandFromRectangleCountsGenericV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:28:00.639906+00:00
-- url     : https://prove2.me/submissions/137369c8-8348-4054-bba6-259b5eb30282

import Theorems.hex_d3.hex_1d.Thm_AvramDividend_Classical_avram_wave4_p1_finite_marked_predictable_measure_unique
import Theorems.hex_c4.hex_4f.Thm_Kyprianou_Ch05_prmCountFirstMomentENNRealV1GenericV1
import Theorems.hex_94.hex_d3.Thm_Kyprianou_Ch05_markedClockRectangleEvalGenericV1
import Theorems.hex_2c.hex_0a.Thm_Kyprianou_Ch05_closedTimeBandIntensityFiniteGenericV1
import Theorems.hex_a1.hex_4e.Thm_Kyprianou_Ch05_predictableClockGeneratorCountsAgreeGenericV1
import Theorems.hex_c3.hex_04.Thm_Kyprianou_Ch05_finiteMarkedClockMeasureGenericV1
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open LevyStochCalc.Poisson
open Kyprianou.Ch05

/-- Generic mark-space extension: predictableCompensationFiniteBandFromRectangleCounts. -/
theorem solution
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (levyMeasure : Measure E) [SigmaFinite levyMeasure]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0,0,0} P levyMeasure)
    (hRect : ∀ (u v : NNReal) (B : Set E) (A : Set Omega),
      u ≤ v → MeasurableSet B → MeasurableSet[F u] A →
      (∫⁻ omega, N.N omega (Set.Ioc (u : Real) (v : Real) ×ˢ B) *
        A.indicator (fun _ => (1 : ENNReal)) omega ∂P) =
      referenceIntensity levyMeasure (Set.Ioc (u : Real) (v : Real) ×ˢ B) * P A)
    (t : NNReal) (B : Set E) (hB : MeasurableSet B)
    (hBfin : levyMeasure B < ⊤)
    (f : ((NNReal × Omega) × E) → ENNReal) (hf : Measurable[F.predictable.prod inferInstance] f) :
    (∫⁻ w, ∫⁻ z in Set.Icc (0 : Real) (t : Real) ×ˢ B,
        f ((z.1.toNNReal, w), z.2) ∂(N.N w) ∂P) =
    (∫⁻ w, ∫⁻ z in Set.Icc (0 : Real) (t : Real) ×ˢ B,
        f ((z.1.toNNReal, w), z.2) ∂(referenceIntensity levyMeasure) ∂P) := by
  have hU : MeasurableSet (Set.Icc (0 : Real) (t : Real) ×ˢ B) :=
    measurableSet_Icc.prod hB
  have hfin := closedTimeBandIntensityFiniteGenericV1 levyMeasure t B hBfin
  have hR : ∀ᵐ w ∂P, N.N w (Set.Icc (0 : Real) (t : Real) ×ˢ B) ≠ ⊤ := by
    filter_upwards [N.integer_valued hU hfin] with w hw
    obtain ⟨k, hk⟩ := hw
    simp [hk]
  obtain ⟨M, hM⟩ := finiteMarkedClockMeasureGenericV1 P F N.N
    (fun S hS => N.measurable_eval hS) t B hB hR
  obtain ⟨Q, hQ⟩ := finiteMarkedClockMeasureGenericV1 P F (fun _ => referenceIntensity levyMeasure)
    (fun _ _ => measurable_const) t B hB (Filter.Eventually.of_forall (fun _ => hfin))
  have hMass : M Set.univ =
      ∫⁻ w, N.N w (Set.Icc (0 : Real) (t : Real) ×ˢ B) ∂P := by
    simpa only [lintegral_one, Measure.restrict_apply_univ] using
      (hM (fun _ => 1) measurable_const).2
  letI : IsFiniteMeasure M := ⟨by
    rw [hMass, prmCountFirstMomentENNRealV1GenericV1 P levyMeasure N _ hU]
    exact lt_top_iff_ne_top.mpr hfin⟩
  have hAgree (D : Set NNReal) (A : Set Omega) (C : Set E)
      (hD : MeasurableSet D) (hC : MeasurableSet C)
      (hDC : MeasurableSet[F.predictable.prod inferInstance] ((D ×ˢ A) ×ˢ C))
      (hGen : (D = {0} ∧ MeasurableSet[F 0] A) ∨
        (∃ i : NNReal, D = Set.Ioi i ∧ MeasurableSet[F i] A)) :
      M ((D ×ˢ A) ×ˢ C) = Q ((D ×ˢ A) ×ˢ C) := by
    rw [markedClockRectangleEvalGenericV1 P F N.N t B hB M (fun g hg => (hM g hg).2)
        D hD A C hC hDC,
      markedClockRectangleEvalGenericV1 P F (fun _ => referenceIntensity levyMeasure)
        t B hB Q (fun g hg => (hQ g hg).2) D hD A C hC hDC]
    exact predictableClockGeneratorCountsAgreeGenericV1 P levyMeasure F N hRect t B hB D A C hC hGen
  have he : M = Q :=
    AvramDividend.Classical.avram_wave4_p1_finite_marked_predictable_measure_unique F M Q
      (fun A C hA hC =>
        hAgree {0} A C (measurableSet_singleton 0) hC
          ((measurableSet_predictable_singleton_bot_prod hA).prod hC) (Or.inl ⟨rfl, hA⟩))
      (fun i A C hA hC =>
        hAgree (Set.Ioi i) A C measurableSet_Ioi hC
          ((measurableSet_predictable_Ioi_prod hA).prod hC) (Or.inr ⟨i, rfl, hA⟩))
  rw [← (hM f hf).2, ← (hQ f hf).2, he]

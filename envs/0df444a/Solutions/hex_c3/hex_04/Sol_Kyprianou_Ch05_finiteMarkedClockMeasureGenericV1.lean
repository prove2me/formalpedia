-- Prove2me | solution 1 for Kyprianou.Ch05.finiteMarkedClockMeasureGenericV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:29:12.345629+00:00
-- url     : https://prove2.me/submissions/2c0c8fc0-220d-4db7-885a-a9900f3f8e1c

import Theorems.hex_45.hex_d2.Thm_Kyprianou_Ch05_localFiniteMarkedKernelGenericV1
import Theorems.hex_e9.hex_ee.Thm_Kyprianou_Ch05_finiteKernelMarkedPushforwardMeasurableGenericV1
import Theorems.hex_19.hex_53.Thm_Kyprianou_Ch05_predictableMarkedProductLeAmbientGenericV1
import Mathlib
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

/-- Generic mark-space extension: finiteMarkedClockMeasure. -/
theorem solution
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (R : Omega → Measure (Real × E))
    (hR : ∀ S : Set (Real × E), MeasurableSet S →
      Measurable (fun w => R w S))
    (t : NNReal) (B : Set E) (hB : MeasurableSet B)
    (hFin : ∀ᵐ w ∂P, R w (Set.Icc (0 : Real) (t : Real) ×ˢ B) ≠ ⊤) :
    ∃ M : @Measure ((NNReal × Omega) × E) (F.predictable.prod inferInstance),
      ∀ f : ((NNReal × Omega) × E) → ENNReal, Measurable[F.predictable.prod inferInstance] f →
        AEMeasurable (fun w => ∫⁻ z in (Set.Icc (0 : Real) (t : Real) ×ˢ B),
          f ((z.1.toNNReal, w), z.2) ∂(R w)) P ∧
        (∫⁻ p, f p ∂M) = (∫⁻ w, ∫⁻ z in Set.Icc (0 : Real) (t : Real) ×ˢ B,
        f ((z.1.toNNReal, w), z.2) ∂(R w) ∂P) := by
  let U : Set (Real × E) := Set.Icc (0 : Real) (t : Real) ×ˢ B
  obtain ⟨κ, hκ, hκeq⟩ := localFiniteMarkedKernelGenericV1 P R hR U (measurableSet_Icc.prod hB) hFin
  let K : Omega → Measure ((NNReal × Omega) × E) := fun w =>
    Measure.map (fun z => ((z.1.toNNReal, w), z.2)) (κ w)
  have hK : Measurable K := finiteKernelMarkedPushforwardMeasurableGenericV1 κ hκ
  have hle := predictableMarkedProductLeAmbientGenericV1 (E := E) F
  refine ⟨(P.bind K).trim hle, fun f hf => ?_⟩
  have hf0 : Measurable f := hf.mono hle le_rfl
  have he : (fun w => ∫⁻ p, f p ∂(K w)) =ᵐ[P]
      (fun w => ∫⁻ z in U, f ((z.1.toNNReal, w), z.2) ∂(R w)) := by
    filter_upwards [hκeq] with w hw
    have hJ : Measurable (fun z : Real × E => ((z.1.toNNReal, w), z.2)) :=
      ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
        measurable_const).prodMk measurable_snd
    change (∫⁻ p, f p ∂(Measure.map (fun z => ((z.1.toNNReal, w), z.2)) (κ w))) = _
    rw [lintegral_map hf0 hJ, hw]
  refine ⟨((Measure.measurable_lintegral hf0).comp hK).aemeasurable.congr he, ?_⟩
  rw [lintegral_trim hle hf, Measure.lintegral_bind hK.aemeasurable hf0.aemeasurable]
  exact lintegral_congr_ae he

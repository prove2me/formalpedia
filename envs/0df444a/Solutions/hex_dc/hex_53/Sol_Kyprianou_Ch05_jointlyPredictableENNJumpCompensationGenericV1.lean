-- Prove2me | solution 1 for Kyprianou.Ch05.jointlyPredictableENNJumpCompensationGenericV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:28:13.871737+00:00
-- url     : https://prove2.me/submissions/a7b2a009-43b3-455b-b156-8f36c3553e6b

import Theorems.hex_4c.hex_5a.Thm_Kyprianou_Ch05_predictableCompensationFromRectangleCountsGenericV1
import Theorems.hex_79.hex_8b.Thm_Kyprianou_Ch05_predictableRectangleCountFactorisationGenericV1
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open LevyStochCalc.Poisson
open Kyprianou.Ch05

/-- Generic mark-space extension: jointlyPredictableENNJumpCompensation. -/
theorem solution
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (levyMeasure : Measure E) [SigmaFinite levyMeasure]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0,0,0} P levyMeasure)
    (hFuture : ∀ (u v : NNReal) (B : Set E),
      u ≤ v → MeasurableSet B →
      ProbabilityTheory.Indep
        (MeasurableSpace.comap
          (fun w => N.N w (Set.Ioc (u : Real) (v : Real) ×ˢ B))
          inferInstance) (F u) P)
    (psi : Real → E → Omega → ENNReal)
    (hPsi : Measurable[F.predictable.prod inferInstance]
      (fun z : (NNReal × Omega) × E => psi (z.1.1 : Real) z.2 z.1.2)) :
    ∀ t : NNReal,
      (∫⁻ omega, (∫⁻ z in Set.prod (Set.Icc (0 : Real) (t : Real)) Set.univ,
        psi z.1 z.2 omega ∂(N.N omega)) ∂P) =
      (∫⁻ omega, (∫⁻ s in Set.Icc (0 : Real) (t : Real),
        (∫⁻ x, psi s x omega ∂levyMeasure) ∂volume) ∂P) := by
  have hRect := predictableRectangleCountFactorisationGenericV1 P levyMeasure F N hFuture
  exact predictableCompensationFromRectangleCountsGenericV1 P levyMeasure F N hRect psi hPsi

-- Prove2me | solution 1 for Kyprianou.Ch03.esscherExponentialDensityConsistent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-18T14:58:53.67808+00:00
-- url     : https://prove2.me/submissions/1854b55c-6e2e-4a61-b602-e459d887d628

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_f5.hex_17.Def_Kyprianou_Ch03_EsscherDensity
import Theorems.hex_77.hex_7e.Thm_Kyprianou_Ch03_esscherDensity_integrabilityAndUnitMean
import Theorems.hex_fc.hex_03.Thm_Kyprianou_Ch03_esscherDensity_densityTimeConsistency
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch03


theorem solution
{Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (X : NNReal → Omega → ℝ)
    (hX : ProbabilityTheory.IsLevyProcess X P)
    (hNatural : IsCompletedNaturalFiltration P X F)
    (T : ProbabilityTheory.LevyKhintchineTriple)
    (hLK : ∀ (t : NNReal) (xi : ℝ),
      charFun (P.map (X t)) xi =
        Complex.exp (((t : ℝ) : ℂ) *
          Kyprianou.Ch01.levyTripleExponent T xi))
    (beta : ℝ)
    (hBeta : IntegrableOn (fun x : ℝ => Real.exp (beta * x))
      {x : ℝ | 1 ≤ |x|} T.levyMeasure) :
    let k := Real.log (∫ omega, Real.exp (beta * X 1 omega) ∂P)
    (∀ t : NNReal,
      Integrable (esscherDensity X beta k t) P ∧
      (∫ omega, esscherDensity X beta k t omega ∂P) = 1) ∧
    (∀ s t : NNReal, s ≤ t →
      ∀ A : Set Omega, MeasurableSet[F s] A →
        (∫ omega, Set.indicator A (esscherDensity X beta k t) omega ∂P) =
        (∫ omega, Set.indicator A (esscherDensity X beta k s) omega ∂P)) := by
  exact ⟨
    Kyprianou.Ch03.esscherDensity_integrabilityAndUnitMean P F X hX hNatural T hLK beta hBeta,
    Kyprianou.Ch03.esscherDensity_densityTimeConsistency P F X hX hNatural T hLK beta hBeta
  ⟩


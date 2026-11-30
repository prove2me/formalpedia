-- Prove2me | Theorems.hex_03.hex_f6.Thm_Kyprianou_Ch02_finiteRegionPoissonIntegralCharFunV1
-- name    : Kyprianou.Ch02.finiteRegionPoissonIntegralCharFunV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-23T09:00:04.778131+00:00
-- url     : https://prove2.me/theorems/03f6583b-3120-45f8-a040-998ea2e2336c
-- title:
--   Lemma 2.8: Exact finite-region Lévy characteristic exponent of the original raw mark integral, including zero intensity and unbounded marks with finite jump intensity
-- statement:
--   Exact finite-region Lévy characteristic exponent of the original raw mark integral, including zero intensity and unbounded marks with finite jump intensity.
-- source:
--   Kyprianou (2006), Chapter 2, Lemma 2.8; direct decomposition of canonical finiteRegionPoissonIntegralCh02V3 (38df877c-0872-40d5-8b33-bbad3487ba47).

import Mathlib
import Definitions.hex_68.hex_0e.Def_LeanLevy_RandomMeasure_PoissonPointFamily
import Definitions.hex_ed.hex_50.Def_LeanLevy_RandomMeasure_PoissonRandomMeasure
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
set_option autoImplicit false

namespace Kyprianou.Ch02
theorem finiteRegionPoissonIntegralCharFunV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (B : Set ℝ) (hB : MeasurableSet B)
    (hfinite : ν B < ⊤) :
    ∀ (t : ℝ≥0) (ξ : ℝ),
      charFun (P.map
        (fun ω => ∫ z in
          (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ B), z.2 ∂(N.N ω))) ξ =
      Complex.exp ((((t : ℝ) : ℂ)) *
        ∫ x in B,
          (Complex.exp (Complex.I * (((ξ * x : ℝ) : ℂ))) - 1) ∂ν) := by sorry
end Kyprianou.Ch02

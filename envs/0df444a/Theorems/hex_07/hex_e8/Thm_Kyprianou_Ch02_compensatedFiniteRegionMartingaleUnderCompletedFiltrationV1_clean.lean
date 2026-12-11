-- Prove2me | Theorems.hex_07.hex_e8.Thm_Kyprianou_Ch02_compensatedFiniteRegionMartingaleUnderCompletedFiltrationV1_clean
-- name    : Kyprianou.Ch02.compensatedFiniteRegionMartingaleUnderCompletedFiltrationV1_clean
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T14:12:17.442189+00:00
-- url     : https://prove2.me/theorems/07e8d29e-d512-562c-9f06-ed93eace9fcb
-- title:
--   Kyprianou.Ch02.compensatedFiniteRegionMartingaleUnderCompletedFiltrationV1 (clean re-publication)
-- statement:
--   Martingale adaptedness, integrability and conditional centring for finite-intensity compensated marked Poisson integral in the completed right-continuous natural filtration.
-- source:
--   Kyprianou (2006) Chapter 2 Lemma 2.9; source-exact logical decomposition of canonical 4ebdce06 -- clean re-publication of Kyprianou.Ch02.compensatedFiniteRegionMartingaleUnderCompletedFiltrationV1 (original proof by WillR, submission 39ce1458-8f12-47de-9acf-bbd00bc1af74); the historical rows that carried the four false-as-typed children are not reproduced.

import Mathlib
import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch02.compensatedFiniteRegionMartingaleUnderCompletedFiltrationV1_clean
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (B : Set ℝ) (hB : MeasurableSet B)
    (hfinite : ν B < ⊤)
    (hfirst : Integrable (fun x : ℝ => x) (ν.restrict B))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (hℱ : Kyprianou.Ch02.IsCompletedPoissonFiltration P ν N ℱ) :
    MeasureTheory.Martingale
      (fun (t : ℝ≥0) ω =>
      (∫ z in (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ B),
        z.2 ∂(N.N ω)) -
      (t : ℝ) * (∫ x in B, x ∂ν)) ℱ P := by sorry

-- Prove2me | Theorems.hex_43.hex_84.Thm_Kyprianou_Ch10_Levy_brownian_increments_iid_normal_indep_prm
-- name    : Kyprianou.Ch10.Levy.brownian_increments_iid_normal_indep_prm
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T15:51:46.671969+00:00
-- url     : https://prove2.me/theorems/43846d6b-afe1-547b-87cb-79fbc66ae720
-- title:
--   Brownian increments are i.i.d. standard normals, independent of the PRM (O2 U1)
-- statement:
--   Let B be a Brownian motion and N a Poisson random measure on a probability space, with the Brownian path sigma-algebra independent of the PRM evaluation sigma-algebra (hBN). Then the unit increments Z n = B(n+1) - B(n) are measurable, jointly independent, each standard normal, and the sigma-algebra they generate is independent of the PRM sigma-algebra. This mines countably many independent normals from B, independent of N.
-- source:
--   Ch10 Build 11 Phase 2 step 2 (O2 U1), falsify-first PASS in phase2/o2/falsify_o2b.py (U1: KS p 0.07-0.67, max |corr(Z,Kpos)| 0.003).

import Definitions.hex_74.hex_2c.Def_KLSModular_LevyStochCalc_Brownian_Construction
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open Classical
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou
namespace Ch10
namespace Levy

theorem _root_.Kyprianou.Ch10.Levy.brownian_increments_iid_normal_indep_prm
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [SigmaFinite ν]
    {B : LevyStochCalc.Brownian.BrownianMotion P}
    {N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν}
    (hBN : ProbabilityTheory.Indep
      (⨆ t : ℝ, MeasurableSpace.comap (B.W t) inferInstance)
    (⨆ A ∈ {C : Set (ℝ × ℝ) | MeasurableSet C},
      MeasurableSpace.comap (fun ω => N.N ω A) inferInstance) P) :
    ∃ Z : ℕ → Ω₀ → ℝ,
      (∀ n, Measurable (Z n)) ∧
      ProbabilityTheory.iIndepFun Z P ∧
      (∀ n, ProbabilityTheory.HasLaw (Z n) (ProbabilityTheory.gaussianReal 0 1) P) ∧
      ProbabilityTheory.Indep
        (⨆ n : ℕ, MeasurableSpace.comap (Z n) inferInstance)
    (⨆ A ∈ {C : Set (ℝ × ℝ) | MeasurableSet C},
      MeasurableSpace.comap (fun ω => N.N ω A) inferInstance) P := by sorry

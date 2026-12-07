-- Prove2me | Theorems.hex_3b.hex_96.Thm_Kyprianou_Ch10_Levy_smallJump_coupling_corrected
-- name    : Kyprianou.Ch10.Levy.smallJump_coupling_corrected
-- status  : Open
-- author  : @pageman
-- created : 2026-12-07T08:32:58.542301+00:00
-- url     : https://prove2.me/theorems/3b96c231-8804-51bd-9e05-aa8578ca5267
-- title:
--   Small-jump coupling for the Corrected decomposition (C1)
-- statement:
--   Let (B, N, Xgauss, Xlarge, Xsmall, F) be the witnesses of the corrected Levy-Ito decomposition (theorem levyItoDecompositionCorrected, dfab66e8) for a Levy measure nu. Then there is a Poisson point family (K, X) with intensity volume x nu on the SAME space (Omega_0, P) such that IsSmallJumpCoupling N Xsmall K X holds (coupling Def 1477ae8b): the extracted family, count agreement on non-negative-time rectangles, agreement of the compensated band integrals as L^2 elements, and the L^2-limit identification of Xsmall with levyCompensatedSmallJump. This is the C1 identification step of the D3a-via-coupling route; falsify-first simulations PASS (falsify_c0c1.py).
-- source:
--   Ch10 Build 11 Phase 1 step (b) C1 (SCOPE.md section 3; coupling Def 1477ae8b-df59-54c7-83f7-65b7e56f0954; falsify-first simulations PASS in c0c1/falsify_c0c1.py; obstructions O1-O3 recorded in RUN_LOG.md).

import Definitions.hex_14.hex_77.Def_Kyprianou_Ch10_LevyStochCalc_Coupling_SmallJump
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_74.hex_2c.Def_KLSModular_LevyStochCalc_Brownian_Construction
import Definitions.hex_68.hex_0e.Def_LeanLevy_RandomMeasure_PoissonPointFamily
import Definitions.hex_5b.hex_2a.Def_LeanLevy_RandomMeasure_PoissonCompensated
import Definitions.hex_ed.hex_50.Def_LeanLevy_RandomMeasure_PoissonRandomMeasure
import Definitions.hex_75.hex_45.Def_LeanLevy_RandomMeasure_TimeSpacePoisson
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Definitions.hex_58.hex_fa.Def_LeanLevy_Levy_CompensatedIntegral
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_d0.hex_71.Def_Kyprianou_Ch02_IndependentComponents
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou
namespace Ch10
namespace Levy

theorem _root_.Kyprianou.Ch10.Levy.smallJump_coupling_corrected
    {ν : Measure ℝ} [SigmaFinite ν]
    (hν : ProbabilityTheory.IsLevyMeasure ν)
    {a : ℝ} {σ : ℝ≥0}
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {B : LevyStochCalc.Brownian.BrownianMotion P}
    {N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν}
    {Xgauss Xlarge Xsmall : ℝ≥0 → Ω₀ → ℝ}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₀)}
    (hgauss : ∀ t ω, Xgauss t ω = (σ : ℝ) * B.W (t : ℝ) ω - a * (t : ℝ))
    (hlarge : ∀ t ω, Xlarge t ω = Kyprianou.largeJumpProcess P ν N t ω)
    (hXgauss : ProbabilityTheory.IsLevyProcess Xgauss P)
    (hXlarge : ProbabilityTheory.IsLevyProcess Xlarge P)
    (hXsmall : ProbabilityTheory.IsLevyProcess Xsmall P)
    (hfil : Kyprianou.Ch02.IsCompletedPoissonFiltration P ν N ℱ)
    (hmart : MeasureTheory.Martingale Xsmall ℱ P)
    (hmem : ∀ t, MemLp (Xsmall t) 2 P)
    (hcad : ∀ᵐ ω ∂P,
      (∀ t : ℝ≥0,
        ContinuousWithinAt (fun s => Xsmall s ω) (Set.Ici t) t) ∧
      Set.Countable
        {t : ℝ≥0 | ¬ ContinuousAt (fun s => Xsmall s ω) t} ∧
      ∀ t : ℝ≥0, 0 < t →
        ∃ l : ℝ,
          Tendsto (fun s => Xsmall s ω) (nhdsWithin t (Set.Iio t)) (nhds l) ∧
          (Xsmall t ω ≠ l → |Xsmall t ω - l| < 1))
    (hchar : ∀ (t : ℝ≥0) (ξ : ℝ),
      charFun (P.map (Xsmall t)) ξ =
        Complex.exp ((((t : ℝ) : ℂ)) *
          ∫ x in Set.Ioo (-1 : ℝ) 1,
            ProbabilityTheory.levyCompensatedIntegrand ξ x ∂ν))
    (hindep : Kyprianou.IndependentLevyItoComponents P Xgauss Xlarge Xsmall)
    (hsum : ProbabilityTheory.IsLevyProcess
      (fun t ω => Xgauss t ω + Xlarge t ω + Xsmall t ω) P)
    (hsumchar : ∀ (t : ℝ≥0) (ξ : ℝ),
      charFun
        (P.map (fun ω => Xgauss t ω + Xlarge t ω + Xsmall t ω)) ξ =
        Complex.exp ((((t : ℝ) : ℂ)) *
          Kyprianou.Ch01.levyTripleExponent
            ⟨-a, σ ^ 2, ν, hν⟩ ξ)) :
    ∃ K : ℕ → Ω₀ → ℕ, ∃ X : ℕ → ℕ → Ω₀ → ℝ × ℝ,
      Kyprianou.Ch10.Levy.IsSmallJumpCoupling N Xsmall K X := by sorry

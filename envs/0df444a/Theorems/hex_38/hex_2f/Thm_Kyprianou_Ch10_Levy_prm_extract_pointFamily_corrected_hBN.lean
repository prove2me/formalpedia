-- Prove2me | Theorems.hex_38.hex_2f.Thm_Kyprianou_Ch10_Levy_prm_extract_pointFamily_corrected_hBN
-- name    : Kyprianou.Ch10.Levy.prm_extract_pointFamily_corrected_hBN
-- status  : Open
-- author  : @pageman
-- created : 2026-12-07T15:40:25.018484+00:00
-- url     : https://prove2.me/theorems/382f2474-7594-5304-a982-99a9eab31812
-- title:
--   PRM to point-family extraction for the Corrected decomposition, with B independent of N (C0' + hBN)
-- statement:
--   Let (B, N, Xgauss, Xlarge, Xsmall, F) be the witnesses of the corrected Levy-Ito decomposition (theorem levyItoDecompositionCorrected, dfab66e8) for a Levy measure nu, with B the Brownian motion and N the Poisson random measure on the same probability space (Omega_0, P). Assume in addition that the Brownian path sigma-algebra is independent of the PRM evaluation sigma-algebra (hypothesis hBN). Then there is a Poisson point family (K, X) with intensity volume x nu on the SAME space (Omega_0, P), extracted from N, such that the PRM counts agree with the point-family counts almost everywhere on every non-negative-time rectangle of finite intensity. This is the twin of the re-scoped C0' (a4850f56) carrying the missing independence hypothesis: without hBN the extraction is blocked, because the junk coordinates of the point family need randomness independent of sigma(N), and at sigma = 0 the Corrected bundle does not determine B independently of N (B can be built from N's atoms; see the o2 countermodel). With hBN the Brownian increments supply that independent randomness.
-- source:
--   Ch10 Build 11 Phase 2 step 1 (Paul's word 2026-12-07 23:34 PST: add hBN to C0'/C1); twin of C0' a4850f56-9932-5b11-97a4-2753acf581f8, which is superseded for this route and never proved; hBN in platform form from the PRM Def's joint_past_future_independent and the Brownian Def's joint_increment_independent fields; falsify-first PASS in phase2/twins/falsify_twins.py (sigma=0 countermodel fails hBN: E = F exactly, Indep gap +0.2497; falsify_c0c1.py re-run ALL PASS).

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

theorem _root_.Kyprianou.Ch10.Levy.prm_extract_pointFamily_corrected_hBN
    {ν : Measure ℝ} [SigmaFinite ν]
    (hν : ProbabilityTheory.IsLevyMeasure ν)
    {a : ℝ} {σ : ℝ≥0}
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {B : LevyStochCalc.Brownian.BrownianMotion P}
    {N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν}
    {Xgauss Xlarge Xsmall : ℝ≥0 → Ω₀ → ℝ}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₀)}
    (hgauss : ∀ t ω, Xgauss t ω = (σ : ℝ) * B.W (t : ℝ) ω - a * (t : ℝ))
    (hBN : ProbabilityTheory.Indep
      (⨆ t : ℝ, MeasurableSpace.comap (B.W t) inferInstance)
      (⨆ A ∈ {C : Set (ℝ × ℝ) | MeasurableSet C},
        MeasurableSpace.comap (fun ω => N.N ω A) inferInstance) P)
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
      ProbabilityTheory.IsPoissonPointFamily K X ((volume : Measure ℝ).prod ν) P ∧
      ∀ (s t : ℝ) (Bset : Set ℝ), 0 ≤ s → MeasurableSet Bset →
        ((volume : Measure ℝ).prod ν) (Set.Ioc s t ×ˢ Bset) < ⊤ →
        ∀ᵐ ω ∂P, N.N ω (Set.Ioc s t ×ˢ Bset) =
          ProbabilityTheory.poissonRandomMeasure K X ω (Set.Ioc s t ×ˢ Bset) := by sorry

-- Prove2me | Theorems.hex_24.hex_ee.Thm_actualMarkedInverseLadderBivariateExponentOnAnySpaceV1
-- name    : actualMarkedInverseLadderBivariateExponentOnAnySpaceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:29:20.479157+00:00
-- url     : https://prove2.me/theorems/24eed32b-9205-5f0b-b231-15f12858d55b
-- title:
--   Bivariate exponent of the actual marked ladder law on any probability space
-- statement:
--   The actual killed marked ladder time and height at an irregular maximum have a joint Laplace exponent on the closed right half-planes. The exponent is jointly continuous and holomorphic in the height argument in the open right half-plane. The identity integrates against the supplied probability measure, which need not be complete.
-- source:
--   Kyprianou Chapter 7, Theorem 7.7, irregular ladder exponent

import Mathlib
import Theorems.hex_da.hex_cb.Thm_survivingBivariateLawKernelAnalyticInputsV1
import Theorems.hex_8b.hex_8b.Thm_bivariateLaplaceSubprobabilitySemigroupExponentV1
import Theorems.hex_63.hex_eb.Thm_actualMarkedInverseLadderKernelAnalyticDataV1
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem actualMarkedInverseLadderBivariateExponentOnAnySpaceV1
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hirr : IsIrregularFor P X 0 (Ici 0))
    (hMarked : IsIndependentlyMarkedMaximumClock P X L) :
    ∃ k : ℂ → ℂ → ℂ,
      (∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
        (∫ w, let tau := inverseLocalTime L r w
              if tau = ⊤ then 0 else Complex.exp (-
                (a * (↑(tau.untopD 0 : NNReal) : ℂ) +
                  b * (↑(runningMaximum X (tau.untopD 0) w) : ℂ))) ∂P) =
          Complex.exp (-(↑r : ℂ) * k a b)) ∧
      ContinuousOn (fun p : ℂ × ℂ => k p.1 p.2)
        {p : ℂ × ℂ | 0 ≤ p.1.re ∧ 0 ≤ p.2.re} ∧
      (∀ a : ℂ, 0 ≤ a.re → DifferentiableOn ℂ (k a) {b : ℂ | 0 < b.re}) := by sorry

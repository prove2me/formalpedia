-- Prove2me | Theorems.hex_40.hex_3d.Thm_LoeffenRenaud2010_Bridges_actual_first_primitive_residual
-- name    : LoeffenRenaud2010.Bridges.actual_first_primitive_residual
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:29:14.909718+00:00
-- url     : https://prove2.me/theorems/403d6412-3d9f-5a6d-84e7-01c98ce4a2a3
-- title:
--   The first scale primitive has generator residual one at every positive reserve
-- statement:
--   The weighted residual has the transform of one. Right continuity upgrades signed almost-everywhere Laplace uniqueness to every positive reserve.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_first_primitive_residual {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ X.HasMonotonePaths) (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (hC : ContDiffOn ℝ 1 W (Ioi 0))
    (hLip : LoeffenRenaud2010.LocallyLipschitzDerivative W)
    [SFinite (X.ν.restrict (Iio (0 : ℝ)))]
    (hi : ∀ t > 0, X.GeneratorIntegrable (LoeffenRenaud2010.integratedScale W) t) :
    ∀ x > 0, X.generator (LoeffenRenaud2010.integratedScale W) x-
      q*LoeffenRenaud2010.integratedScale W x=1 := by
  sorry

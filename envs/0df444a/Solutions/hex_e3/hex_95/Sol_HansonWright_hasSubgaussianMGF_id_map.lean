-- Prove2me | solution 1 for HansonWright.hasSubgaussianMGF_id_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:01:26.973991+00:00
-- url     : https://prove2.me/submissions/54c6a655-ad93-4dc8-84f9-00a22a90ecd6

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_af.hex_63.Thm_HansonWright_mgf_id_map_eq
import Theorems.hex_06.hex_ac.Thm_HansonWright_integrable_exp_mul_id_map
import Theorems.hex_91.hex_dc.Thm_IsSubGaussian_integrable_exp_mul


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {μ : Measure Ω} {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) :
    HasSubgaussianMGF id c (μ.map X) where
  integrable_exp_mul t := integrable_exp_mul_id_map h.aemeasurable (h.integrable_exp_mul t)
  mgf_le t := by
    rw [mgf_id_map_eq h.aemeasurable t]
    exact h.mgf_le t
end HansonWright

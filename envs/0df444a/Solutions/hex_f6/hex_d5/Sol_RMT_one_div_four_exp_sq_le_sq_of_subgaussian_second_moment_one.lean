-- Prove2me | solution 1 for RMT.one_div_four_exp_sq_le_sq_of_subgaussian_second_moment_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:32:34.435697+00:00
-- url     : https://prove2.me/submissions/d0c37552-4859-4826-961e-36244d802192

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_84.hex_74.Thm_HansonWright_integral_sq_le_of_hasSubgaussianMGF_of_le
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {K : ℝ}
    (hK : 0 < K)
    (hX_subG : HasSubgaussianMGF X ⟨(2 * K) ^ 2, sq_nonneg (2 * K)⟩ μ)
    (hsecond : ∫ ω, X ω ^ 2 ∂μ = 1) :
    1 / (4 * exp 1 ^ 2) ≤ K ^ 2 := by
  have hCpos : 0 < (2 * K) ^ 2 := by positivity
  have hsq_le :=
    HansonWright.integral_sq_le_of_hasSubgaussianMGF_of_le
      (μ := μ) hX_subG (C0 := (2 * K) ^ 2) hCpos (by rfl)
  have hone_le : 1 ≤ exp 1 * ((2 * K) ^ 2 * exp 1) := by
    calc
      1 = ∫ ω, X ω ^ 2 ∂μ := hsecond.symm
      _ ≤ exp 1 * ((2 * K) ^ 2 * exp 1) := hsq_le
  have hone_le' : 1 ≤ 4 * exp 1 ^ 2 * K ^ 2 := by
    calc
      1 ≤ exp 1 * ((2 * K) ^ 2 * exp 1) := hone_le
      _ = 4 * exp 1 ^ 2 * K ^ 2 := by ring
  have hden_pos : 0 < 4 * exp 1 ^ 2 := by positivity
  have hone_le'' : 1 ≤ K ^ 2 * (4 * exp 1 ^ 2) := by
    nlinarith
  exact (div_le_iff₀ hden_pos).mpr hone_le''
end RMT

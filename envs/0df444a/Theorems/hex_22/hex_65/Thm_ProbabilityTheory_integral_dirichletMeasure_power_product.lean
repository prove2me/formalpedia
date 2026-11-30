-- Prove2me | Theorems.hex_22.hex_65.Thm_ProbabilityTheory_integral_dirichletMeasure_power_product
-- name    : ProbabilityTheory.integral_dirichletMeasure_power_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:08:34.119591+00:00
-- url     : https://prove2.me/theorems/22655d19-6f36-4ebb-b1be-d8068e134a59
-- title:
--   Probability Theory: integral dirichlet Measure power product
-- statement:
--   The integral of a power product (generalized monomial) against the Dirichlet measure.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real/Moments.lean#L31-L81
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real/Moments.lean#L31-L81

module
public import Mathlib.Probability.Moments.Variance
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_6e.hex_35.Def_Dirichlet_Real_Moments
set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical

theorem ProbabilityTheory.integral_dirichletMeasure_power_product {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain)
    (m : ι → ℝ) (hm : b + m ∈ mvRealBetaDomain) :
    ∫ u, (∏ i, u i ^ m i) ∂(dirichletMeasure b) =
      (Gamma (∑ i, b i) / Gamma (∑ i, (b i + m i))) *
        ∏ i, (Gamma (b i + m i) / Gamma (b i)) := by sorry

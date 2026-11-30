-- Prove2me | Theorems.hex_0f.hex_32.Thm_ProbabilityTheory_lintegral_dirichletMonomial_eq_mvRealBeta
-- name    : ProbabilityTheory.lintegral_dirichletMonomial_eq_mvRealBeta
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:07:16.078724+00:00
-- url     : https://prove2.me/theorems/0f32c80a-4ba7-4e00-a21d-1c41b4a8456a
-- title:
--   Probability Theory: lintegral dirichlet Monomial eq mv Real Beta
-- statement:
--   The nonnegative Dirichlet monomial integral, used to establish integrability before passing
--   to the Bochner integral.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Integral/Real.lean#L63-L198
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Integral/Real.lean#L63-L198

module
public import Definitions.hex_3f.hex_b8.Def_Dirichlet_Beta_Real
public import Definitions.hex_88.hex_be.Def_StdSimplexMeasure_Integral
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_d1.hex_96.Def_Dirichlet_Integral_Real
set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal Classical
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]

theorem ProbabilityTheory.lintegral_dirichletMonomial_eq_mvRealBeta {b : ι → ℝ}
    (hb : b ∈ mvRealBetaDomain) :
    ∫⁻ u in Convexity.StdSimplex.coordinateSet ℝ ι, ENNReal.ofReal (∏ i, u i ^ (b i - 1)) ∂stdSimplexMeasure =
      ENNReal.ofReal (mvRealBeta b) := by sorry

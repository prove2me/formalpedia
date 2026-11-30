-- Prove2me | Theorems.hex_47.hex_7f.Thm_ProbabilityTheory_integrableOn_mvRealBetaMonomial
-- name    : ProbabilityTheory.integrableOn_mvRealBetaMonomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:06:49.052259+00:00
-- url     : https://prove2.me/theorems/477fa961-ca6c-51e4-8a15-5aceb2d30d80
-- title:
--   Probability Theory: integrable On mv Real Beta Monomial
-- statement:
--   A real Dirichlet monomial is integrable at positive parameters, including when the
--   index type is empty. This is the shared majorant for complex Dirichlet integrals.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Integral/Real.lean#L234-L245
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Integral/Real.lean#L234-L245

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

theorem ProbabilityTheory.integrableOn_mvRealBetaMonomial {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) :
    IntegrableOn (fun u : ι → ℝ ↦ ∏ i, u i ^ (b i - 1))
      (Convexity.StdSimplex.coordinateSet ℝ ι) stdSimplexMeasure := by sorry

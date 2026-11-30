-- Prove2me | Theorems.hex_28.hex_86.Thm_ProbabilityTheory_mvRealBeta_fin_two
-- name    : ProbabilityTheory.mvRealBeta_fin_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:56:18.460241+00:00
-- url     : https://prove2.me/theorems/288691a8-a89a-5c5d-baae-87631036d662
-- title:
--   Probability Theory: mv Real Beta fin two
-- statement:
--   In the two-variable case, `mvRealBeta` is the ordinary beta function.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real/Marginals.lean#L43-L45
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real/Marginals.lean#L43-L45

module
public import Definitions.hex_b4.hex_ba.Def_Dirichlet_Real_Aggregation
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Moments.Variance
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_23.hex_d8.Def_StdSimplexMeasure_MomentDetermination
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_6b.hex_53.Def_Dirichlet_Real_Marginals
set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical

theorem ProbabilityTheory.mvRealBeta_fin_two (α β : ℝ) :
    mvRealBeta (![α, β] : Fin 2 → ℝ) = beta α β := by sorry

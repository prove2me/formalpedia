-- Prove2me | Theorems.hex_1a.hex_fd.Thm_ProbabilityTheory_dirichletPdf_fin_two
-- name    : ProbabilityTheory.dirichletPdf_fin_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:56:29.648377+00:00
-- url     : https://prove2.me/theorems/1afd7e6d-d02d-57ed-b2e2-8fb2411c8ea5
-- title:
--   Probability Theory: dirichlet Pdf fin two
-- statement:
--   The two-variable `ENNReal`-valued Dirichlet density is the beta density.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real/Marginals.lean#L87-L89
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real/Marginals.lean#L87-L89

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

theorem ProbabilityTheory.dirichletPdf_fin_two (α β x : ℝ) :
    dirichletPdf (![α, β] : Fin 2 → ℝ) ![x, 1 - x] = betaPDF α β x := by sorry

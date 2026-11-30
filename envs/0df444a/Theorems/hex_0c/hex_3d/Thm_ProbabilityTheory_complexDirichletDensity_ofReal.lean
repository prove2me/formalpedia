-- Prove2me | Theorems.hex_0c.hex_3d.Thm_ProbabilityTheory_complexDirichletDensity_ofReal
-- name    : ProbabilityTheory.complexDirichletDensity_ofReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:44:53.380637+00:00
-- url     : https://prove2.me/theorems/0c3d1ce1-10a5-5480-b195-194ec4f6e235
-- title:
--   Probability Theory: complex Dirichlet Density of Real
-- statement:
--   At positive real parameters the normalized complex density is the real probability
--   density, regarded as complex-valued.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Bridge.lean#L82-L88
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Bridge.lean#L82-L88

module
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_32.hex_b7.Def_Dirichlet_Bridge
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]

theorem ProbabilityTheory.complexDirichletDensity_ofReal [Nonempty ι]
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) (u : ι → ℝ) :
    complexDirichletDensity (fun i ↦ (b i : ℂ)) u = (dirichletPdfReal b u : ℂ) := by sorry

-- Prove2me | Theorems.hex_41.hex_44.Thm_UnitaryProducts_Separation_analyticAt_frameMult_zero
-- name    : UnitaryProducts.Separation.analyticAt_frameMult_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:12:02.165065+00:00
-- url     : https://prove2.me/theorems/4144ea8b-4fc5-55e2-8f30-6369a5bd47fa
-- title:
--   Separation: analytic At frame Mult zero
-- statement:
--   The apparent singularity of the scalar frame multiplier at zero is removable analytically.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/SeparatedFrameKernel.lean#L42-L51
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/SeparatedFrameKernel.lean#L42-L51

module
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_0b.hex_6e.Def_UnitaryProducts_Matrix_ExponentialEigenvectors
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_24.hex_9d.Def_UnitaryProducts_Corrector_SeparatedFrameKernel
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ContDiff FourierTransform Manifold
open Complex MeasureTheory Set Filter Function
noncomputable section
open UnitaryProducts UnitaryProducts.Separation

theorem UnitaryProducts.Separation.analyticAt_frameMult_zero : AnalyticAt ℝ UnitaryProducts.Corrector.frameMult 0 := by sorry

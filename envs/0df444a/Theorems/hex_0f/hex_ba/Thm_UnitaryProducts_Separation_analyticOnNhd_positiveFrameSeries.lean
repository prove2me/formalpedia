-- Prove2me | Theorems.hex_0f.hex_ba.Thm_UnitaryProducts_Separation_analyticOnNhd_positiveFrameSeries
-- name    : UnitaryProducts.Separation.analyticOnNhd_positiveFrameSeries
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:09:27.457036+00:00
-- url     : https://prove2.me/theorems/0fba0ab7-5763-572c-9bfd-946f4e335c09
-- title:
--   Separation: analytic On Nhd positive Frame Series
-- statement:
--   Analyticity of the positive partial-fraction series inside its convergence disk.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/SeparatedFrameKernel.lean#L34-L39
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/SeparatedFrameKernel.lean#L34-L39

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

theorem UnitaryProducts.Separation.analyticOnNhd_positiveFrameSeries : AnalyticOnNhd ℂ
    (UnitaryProducts.Corrector.positiveFrameSeries : ℂ → ℂ) (Metric.ball 0 (2 * Real.pi)) := by sorry

-- Prove2me | Theorems.hex_07.hex_b5.Thm_HsVirial_lintegral_abs_mayerKernel_eq_sum_NBC_region_measure
-- name    : HsVirial.lintegral_abs_mayerKernel_eq_sum_NBC_region_measure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:29:25.969279+00:00
-- url     : https://prove2.me/theorems/07b53e93-8023-56be-94f5-47e9751282d4
-- title:
--   Hs Virial: lintegral abs mayer Kernel eq sum NBC region measure
-- statement:
--   The Hs Virial construction uses the lintegral abs mayer Kernel eq sum NBC region measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L617-L655
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L617-L655

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder (Sym2 V)]

theorem HsVirial.lintegral_abs_mayerKernel_eq_sum_NBC_region_measure
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (active : X → Sym2 V → Bool)
    (hmeas : ∀ T ∈ treeUniverse, MeasurableSet (nbcRegion active T)) :
    (∫⁻ x, absMayerIntegrand active x ∂μ) =
      ∑ T ∈ treeUniverse, μ (nbcRegion active T) := by sorry

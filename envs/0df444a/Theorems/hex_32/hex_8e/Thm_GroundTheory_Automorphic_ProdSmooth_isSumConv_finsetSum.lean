-- Prove2me | Theorems.hex_32.hex_8e.Thm_GroundTheory_Automorphic_ProdSmooth_isSumConv_finsetSum
-- name    : GroundTheory.Automorphic.ProdSmooth.isSumConv_finsetSum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:24:34.234253+00:00
-- url     : https://prove2.me/theorems/328e10a3-5f20-5b79-b5f1-4082e0b2d423
-- title:
--   Prod Smooth: is Sum Conv finset Sum
-- statement:
--   The Prod Smooth construction uses the is Sum Conv finset Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AdelicDixmierMalliavinProduct.lean#L185-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AdelicDixmierMalliavinProduct.lean#L185-L193

import Mathlib
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_c1.hex_ae.Def_GroundTheory_AutomorphicForms_AdelicDixmierMalliavinProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open scoped Manifold ContDiff Topology
open Set MeasureTheory Measure Topology Pointwise
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory.Automorphic.ProdSmooth
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {A : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
  {B : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G]
variable (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (P : (G → ℂ) → Prop)

theorem GroundTheory.Automorphic.ProdSmooth.isSumConv_finsetSum {ι : Type*} (s : Finset ι) {F : ι → G → ℂ}
    (hF : ∀ i ∈ s, IsSumConv μ P (F i)) : IsSumConv μ P (∑ i ∈ s, F i) := by sorry

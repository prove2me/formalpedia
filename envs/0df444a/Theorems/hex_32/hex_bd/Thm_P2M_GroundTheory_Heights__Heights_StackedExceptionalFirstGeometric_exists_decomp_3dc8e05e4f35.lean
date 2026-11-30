-- Prove2me | Theorems.hex_32.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_decomp_3dc8e05e4f35
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_decomp_3dc8e05e4f35
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:59:03.459788+00:00
-- url     : https://prove2.me/theorems/32bd442f-64ac-40b2-85b7-e2fea5845c75
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric exists decomp 3dc8e05e4f35: P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric exists decomp 3dc8e05e4f35
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric exists decomp 3dc8e05e4f35 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric exists decomp 3dc8e05e4f35 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L23-L34

import Mathlib
import Definitions.hex_d2.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExc
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
  Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
variable {K : Type} [Field K] [NumberField K] {i : ℕ}

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_decomp_3dc8e05e4f35 {F F' : HermLattice K i} (hle : F'.lattice ≤ F.lattice)
    (hcov : ∀ N : Submodule (𝓞 K) (Fin i → K), F'.lattice ≤ N → N ≤ F.lattice → N = F'.lattice ∨ N = F.lattice)
    {y : Fin i → K} (hyF : y ∈ F.lattice) (hy : y ∉ F'.lattice) {x : Fin i → K} (hx : x ∈ F.lattice) :
    ∃ z ∈ F'.lattice, ∃ μ : 𝓞 K, x = z + μ • y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalFirstGeometric».«exists_decomp» := P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_decomp_3dc8e05e4f35

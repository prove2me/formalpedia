-- Prove2me | Theorems.hex_30.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_mem_dualIdeal_of_isLinAt_quad_ae3b2d1fb0be
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_mem_dualIdeal_of_isLinAt_quad_ae3b2d1fb0be
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:57:45.374585+00:00
-- url     : https://prove2.me/theorems/301a3543-7716-5feb-b0e6-ed4c1ebaf646
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric mem dual Ideal of is Lin At quad ae3b2d1fb0be: P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric mem dual
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric mem dual Ideal of is Lin At quad ae3b2d1fb0be construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric mem dual Ideal of is Lin At quad ae3b2d1fb0be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L145-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L145-L154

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
variable {T : Type} [Fintype T] [DecidableEq T]

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_mem_dualIdeal_of_isLinAt_quad_ae3b2d1fb0be {F' : HermLattice K i} {b' : Module.Basis T ℤ (dualLattice F')}
    {f₁ f₂ f₃ f₄ : MRing (dualBlocks T)} {v₁ v₂ v₃ v₄ : Fin i → K} (h₁ : IsLinAt b' f₁ v₁) (h₂ : IsLinAt b' f₂ v₂)
    (h₃ : IsLinAt b' f₃ v₃) (h₄ : IsLinAt b' f₄ v₄)
    (hq : formCoord v₁ * formCoord v₂ = formCoord v₃ * formCoord v₄) :
    f₁ * f₂ - f₃ * f₄ ∈ dualIdeal b' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalFirstGeometric».«mem_dualIdeal_of_isLinAt_quad» := P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_mem_dualIdeal_of_isLinAt_quad_ae3b2d1fb0be

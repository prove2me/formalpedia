-- Prove2me | Theorems.hex_07.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_isLinAt_linD_651f125f7cf5
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_isLinAt_linD_651f125f7cf5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:57:46.72013+00:00
-- url     : https://prove2.me/theorems/07cd677b-f9e9-53a1-860a-f369f615f889
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric is Lin At lin D 651f125f7cf5: P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric is Lin At lin D 651f125f7c
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric is Lin At lin D 651f125f7cf5 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric is Lin At lin D 651f125f7cf5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L129-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L129-L136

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

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_isLinAt_linD_651f125f7cf5 {F' : HermLattice K i} (b' : Module.Basis T ℤ (dualLattice F')) (m : T → ℤ) :
    IsLinAt b' (linD m) (∑ s, m s • (b' s : Fin i → K)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalFirstGeometric».«isLinAt_linD» := P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_isLinAt_linD_651f125f7cf5

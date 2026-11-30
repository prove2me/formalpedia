-- Prove2me | Theorems.hex_1f.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_exists_basis_ne_ed19a550c38e
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_exists_basis_ne_ed19a550c38e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:44:26.676133+00:00
-- url     : https://prove2.me/theorems/1f2dac80-9cf9-550c-bfd4-704ce32aefff
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates exists basis ne ed19a550c38e: P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates exists basis ne ed19a550c38e
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates exists basis ne ed19a550c38e construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates exists basis ne ed19a550c38e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCoords.lean#L124-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCoords.lean#L124-L129

import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChart
import Definitions.hex_28.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcResidueExists
import Definitions.hex_64.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCoords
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
open NumberField Matrix StackedExceptionalFirstGeometric
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalCoordinates
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
variable {F F' : HermLattice K i}

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_exists_basis_ne_ed19a550c38e {D T k : Type} [AddCommGroup D] [AddCommGroup k] (b : Module.Basis T ℤ D) (L : D →+ k)
    {φ : D} (hφ : L φ ≠ 0) : ∃ t, L (b t) ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalCoordinates».«exists_basis_ne» := P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_exists_basis_ne_ed19a550c38e

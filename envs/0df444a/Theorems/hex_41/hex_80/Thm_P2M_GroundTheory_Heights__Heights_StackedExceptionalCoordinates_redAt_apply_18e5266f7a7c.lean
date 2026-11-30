-- Prove2me | Theorems.hex_41.hex_80.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_redAt_apply_18e5266f7a7c
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_redAt_apply_18e5266f7a7c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:43:52.080705+00:00
-- url     : https://prove2.me/theorems/4180a349-03ba-5077-bbc8-f65871f1df1d
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates red At apply 18e5266f7a7c: P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates red At apply 18e5266f7a7c
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates red At apply 18e5266f7a7c construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates red At apply 18e5266f7a7c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCoords.lean#L121-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCoords.lean#L121-L122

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

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_redAt_apply_18e5266f7a7c (F : HermLattice K i) {k : Type} [CommRing k] (ρ : 𝓞 K →+* k) (w : Fin i → K)
    (hw : w ∈ F.lattice) (φ : dualLattice F) : redAt F ρ w hw φ = ρ (intAt F w hw φ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalCoordinates».«redAt_apply» := P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_redAt_apply_18e5266f7a7c

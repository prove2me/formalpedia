-- Prove2me | Theorems.hex_11.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_comap_linPrime_20beba138064
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_comap_linPrime_20beba138064
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:42:24.904145+00:00
-- url     : https://prove2.me/theorems/11c49fca-1c23-4891-80ea-f4fc6c14a282
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Second Geometric comap lin Prime 20beba138064: P2 M Ground Theory Heights  Heights Stacked Exceptional Second Geometric comap lin Prime 20beba13
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Second Geometric comap lin Prime 20beba138064 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Second Geometric comap lin Prime 20beba138064 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoSecond.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoSecond.lean#L15-L19

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_b8.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoSecond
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalSecondGeometric
variable {T : Type} [Fintype T] {k : Type} [Field k]

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_comap_linPrime_20beba138064 {n : ℕ} (α : T → k) (M : T → Fin n → k) :
    (linPrime α M).comap (C : ℤ →+* MRing (stackedBlocks T)) = RingHom.ker (Int.castRingHom k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalSecondGeometric».«comap_linPrime» := P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_comap_linPrime_20beba138064

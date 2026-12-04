-- Prove2me | Theorems.hex_30.hex_74.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordGeometricNumber_isWH_iff_c5edc6cec98c
-- name    : P2M_GroundTheory_Heights__Heights_IntegralCoordGeometricNumber_isWH_iff_c5edc6cec98c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:00:48.954513+00:00
-- url     : https://prove2.me/theorems/307427b6-21d6-5971-8be6-49b3a39f3a02
-- title:
--   P2 M Ground Theory Heights  Heights Integral Coord Geometric Number is WH iff c5edc6cec98c: P2 M Ground Theory Heights  Heights Integral Coord Geometric Number is WH iff c5edc6cec98c
-- statement:
--   The P2 M Ground Theory Heights  Heights Integral Coord Geometric Number is WH iff c5edc6cec98c construction uses the P2 M Ground Theory Heights  Heights Integral Coord Geometric Number is WH iff c5edc6cec98c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordGeoNum.lean#L45-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordGeoNum.lean#L45-L59

import Mathlib
import Definitions.hex_b6.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordGeoNum
import Definitions.hex_08.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PIntCoordGeoNum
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
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.IntegralCoordGeometricNumber
variable {T T₂ : Type} [Fintype T] [DecidableEq T] [Fintype T₂] [DecidableEq T₂]
omit [DecidableEq T]

theorem P2M_GroundTheory_Heights__Heights_IntegralCoordGeometricNumber_isWH_iff_c5edc6cec98c {R : Type} [CommRing R] (f : MRingOver R (dualBlocks T)) (m : Unit → ℕ) :
    IsWeightedHomogeneous (NumbersDVR.blockWeight (dualBlocks T)) f m ↔ f.IsHomogeneous (m ()) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IntegralCoordGeometricNumber».«isWH_iff» := P2M_GroundTheory_Heights__Heights_IntegralCoordGeometricNumber_isWH_iff_c5edc6cec98c

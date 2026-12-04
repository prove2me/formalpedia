-- Prove2me | Theorems.hex_08.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordGeometricNumber_substR_substR_6bc6fb14301a
-- name    : P2M_GroundTheory_Heights__Heights_IntegralCoordGeometricNumber_substR_substR_6bc6fb14301a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:49:41.44338+00:00
-- url     : https://prove2.me/theorems/08dc7f20-1497-59a4-a525-20e827470f7a
-- title:
--   P2 M Ground Theory Heights  Heights Integral Coord Geometric Number subst R subst R 6bc6fb14301a: P2 M Ground Theory Heights  Heights Integral Coord Geometric Number subst R subst R 6bc6fb14301a
-- statement:
--   The P2 M Ground Theory Heights  Heights Integral Coord Geometric Number subst R subst R 6bc6fb14301a construction uses the P2 M Ground Theory Heights  Heights Integral Coord Geometric Number subst R subst R 6bc6fb14301a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordGeoNum.lean#L27-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordGeoNum.lean#L27-L41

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
omit [DecidableEq T₂]

theorem P2M_GroundTheory_Heights__Heights_IntegralCoordGeometricNumber_substR_substR_6bc6fb14301a (R : Type) [CommRing R] {A : Matrix T T₂ ℤ} {B : Matrix T₂ T ℤ}
    (hAB : A * B = 1) (f : MRingOver R (dualBlocks T)) : substR R A (substR R B f) = f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IntegralCoordGeometricNumber».«substR_substR» := P2M_GroundTheory_Heights__Heights_IntegralCoordGeometricNumber_substR_substR_6bc6fb14301a

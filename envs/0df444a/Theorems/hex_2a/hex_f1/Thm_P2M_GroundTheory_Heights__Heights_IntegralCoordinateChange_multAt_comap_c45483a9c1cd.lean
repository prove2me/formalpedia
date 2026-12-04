-- Prove2me | Theorems.hex_2a.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_multAt_comap_c45483a9c1cd
-- name    : P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_multAt_comap_c45483a9c1cd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:41:58.369891+00:00
-- url     : https://prove2.me/theorems/2af1ddb9-a9ab-5dbc-9503-46464a8cb684
-- title:
--   P2 M Ground Theory Heights  Heights Integral Coordinate Change mult At comap c45483a9c1cd: P2 M Ground Theory Heights  Heights Integral Coordinate Change mult At comap c45483a9c1cd
-- statement:
--   The P2 M Ground Theory Heights  Heights Integral Coordinate Change mult At comap c45483a9c1cd construction uses the P2 M Ground Theory Heights  Heights Integral Coordinate Change mult At comap c45483a9c1cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordChange.lean#L175-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordChange.lean#L175-L190

import Mathlib
import Definitions.hex_9a.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordChange
import Definitions.hex_b6.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordGeoNum
import Definitions.hex_40.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordArInt
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_d0.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PIntCoordChange
import Theorems.hex_c5.hex_30.Thm_P2M_GroundTheory_Heights__Heights_Bridge_GeoNum_multAt_comap_fc3e2b0146c7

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.IntegralCoordinateChange
variable {T T₂ : Type} [Fintype T] [DecidableEq T] [Fintype T₂] [DecidableEq T₂]

theorem P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_multAt_comap_c45483a9c1cd {A : Matrix T T₂ ℤ} {B : Matrix T₂ T ℤ} (hAB : A * B = 1) (hBA : B * A = 1)
    (J W : Ideal (MRing (dualBlocks T))) (hW : W.IsPrime) :
    Geo.multAt (J.comap (intCoordSubst A)) (W.comap (intCoordSubst A)) = Geo.multAt J W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IntegralCoordinateChange».«multAt_comap» := P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_multAt_comap_c45483a9c1cd

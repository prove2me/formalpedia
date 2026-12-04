-- Prove2me | Theorems.hex_46.hex_09.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_pt_pt_bcebbf823aea
-- name    : P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_pt_pt_bcebbf823aea
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:41:42.403419+00:00
-- url     : https://prove2.me/theorems/460946cc-a68c-5980-8a06-6c2cdb483f39
-- title:
--   P2 M Ground Theory Heights  Heights Integral Coordinate Change pt pt bcebbf823aea: P2 M Ground Theory Heights  Heights Integral Coordinate Change pt pt bcebbf823aea
-- statement:
--   The P2 M Ground Theory Heights  Heights Integral Coordinate Change pt pt bcebbf823aea construction uses the P2 M Ground Theory Heights  Heights Integral Coordinate Change pt pt bcebbf823aea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordChange.lean#L232-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordChange.lean#L232-L242

import Mathlib
import Definitions.hex_9a.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordChange
import Definitions.hex_b6.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordGeoNum
import Definitions.hex_40.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordArInt
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_d0.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PIntCoordChange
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
omit [DecidableEq T]

theorem P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_pt_pt_bcebbf823aea {A : Matrix T T₂ ℤ} {B : Matrix T₂ T ℤ} (hBA : B * A = 1) (z : (Σ _ : Unit, T₂) → ℂ) :
    intCoordPt A (intCoordPt B z) = z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IntegralCoordinateChange».«pt_pt» := P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_pt_pt_bcebbf823aea

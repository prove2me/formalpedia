-- Prove2me | Theorems.hex_3e.hex_ff.Thm_GlobalTheory_PtRigid_pointRigid_of_hasRigidCoords
-- name    : GlobalTheory.PtRigid.pointRigid_of_hasRigidCoords
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T01:32:40.985985+00:00
-- url     : https://prove2.me/theorems/3effc23a-1274-5000-b8ea-2629634ca440
-- title:
--   Pt Rigid: point Rigid of has Rigid Coords
-- statement:
--   The Pt Rigid construction uses the point Rigid of has Rigid Coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPointRigidBoundaryFamilyOfRigidCoordinates.lean#L16-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPointRigidBoundaryFamilyOfRigidCoordinates.lean#L16-L69

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_fa.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusMemOfSepAtBTate
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_2f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSubfieldOfBilinFormBasisMonomialsStatement
import Definitions.hex_a8.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitTauScaledGeneratorTorusMonomialStatement
import Definitions.hex_d5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodGeneratorsAgreeOverAlgClosedSubfieldStatement
import Definitions.hex_7e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPointRigidBoundaryFamilyOfRigidCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PtRigid

theorem GlobalTheory.PtRigid.pointRigid_of_hasRigidCoords : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H} (Xo : Moduli Dw l) (c : Coeff l) (φ : InvFun (𝓞 E)), ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (C : MonoFam Xo c φ R), HasRigidCoords C → PointRigid C := by sorry

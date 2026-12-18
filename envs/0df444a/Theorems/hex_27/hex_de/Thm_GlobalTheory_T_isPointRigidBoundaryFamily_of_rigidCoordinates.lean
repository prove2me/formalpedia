-- Prove2me | Theorems.hex_27.hex_de.Thm_GlobalTheory_T_isPointRigidBoundaryFamily_of_rigidCoordinates
-- name    : GlobalTheory.T.isPointRigidBoundaryFamily_of_rigidCoordinates
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T01:50:23.087305+00:00
-- url     : https://prove2.me/theorems/27debd23-d6bc-56a0-8d68-98016eea44cb
-- title:
--   T: is Point Rigid Boundary Family of rigid Coordinates
-- statement:
--   The T construction uses the is Point Rigid Boundary Family of rigid Coordinates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPointRigidBoundaryFamilyOfRigidCoordinatesStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPointRigidBoundaryFamilyOfRigidCoordinatesStatement.lean#L10-L11

import Mathlib
import Definitions.hex_7e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPointRigidBoundaryFamilyOfRigidCoordinates
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_03.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPointRigidBoundaryFamilyOfRigidCoordinatesStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isPointRigidBoundaryFamily_of_rigidCoordinates : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H} (Xo : Moduli Dw l) (c : Coeff l) (φ : InvFun (𝓞 E)), ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (C : MonoFam Xo c φ R), HasRigidCoords C → PointRigid C := by sorry

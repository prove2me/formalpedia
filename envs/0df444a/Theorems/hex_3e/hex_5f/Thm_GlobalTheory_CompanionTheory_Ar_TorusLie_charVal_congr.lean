-- Prove2me | Theorems.hex_3e.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_TorusLie_charVal_congr
-- name    : GlobalTheory.CompanionTheory.Ar.TorusLie.charVal_congr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:21:55.329038+00:00
-- url     : https://prove2.me/theorems/3e5fc2da-33c0-4316-95c2-f03d5170b59f
-- title:
--   Torus Lie: char Val congr
-- statement:
--   The Torus Lie construction uses the char Val congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsCocharacterLieModel.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsCocharacterLieModel.lean#L16-L25

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_b5.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharValMultiplicativeStatement
import Definitions.hex_9d.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCocharacterLieModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TorusLie
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.Ar.TorusLie.charVal_congr {A : Type} [CommRing A] {a a' : Sp A ⟶ S} (t : Over.mk a ⟶ splitTorus S X)
    (t' : Over.mk a' ⟶ splitTorus S X) (h : t.left = t'.left) (χ : X) : charVal t χ = charVal t' χ := by sorry

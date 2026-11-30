-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieTw.castPt_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:52:14.156371+00:00
-- url     : https://prove2.me/submissions/bfecc80d-477f-4386-8518-80e096d2b945

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_0a.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackMap
import Definitions.hex_72.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedHodgeCptCompare

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieTw
variable {S : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R'] {G : Over S} [GrpObj G]
namespace GlobalTheory.CompanionTheory.Ar.LieTw
theorem _root_.solution {x y : Sp R ⟶ S} {L : Type} [AddCommGroup L] [Module R L] (h : x = y) (M : LieModel G x L)
    (e : L) : ((castPt h M).pt e).left = (M.pt e).left := by
  subst h
  rfl
end GlobalTheory.CompanionTheory.Ar.LieTw

-- Prove2me | solution 1 for GlobalTheory.ArcPull.cPoint_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:57:35.736427+00:00
-- url     : https://prove2.me/submissions/e6eafb18-bac7-4114-90ce-712f567717eb

import Mathlib
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_65.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValEqOfAppInjective
import Definitions.hex_06.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBimultOfIsPullDeg
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'}
variable {D : DegPre R} {D' : DegPre R'} (hD : IsPullDeg φ D D')
namespace GlobalTheory.ArcPull
theorem _root_.solution {T : Over (Sp R)} {T' : Over (Sp R')} (h : T'.left ⟶ T.left) (hh : T'.hom ≫ spMap φ = h ≫ T.hom)
    (x : D'.X) : (cP D' T' x).left ≫ proj hD = h ≫ (cP D T (hD.xe x)).left := by
  show (T'.hom ≫ (D'.c x).left) ≫ proj hD = h ≫ T.hom ≫ (D.c (hD.xe x)).left
  rw [Category.assoc, hD.c_pr, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) hh
end GlobalTheory.ArcPull

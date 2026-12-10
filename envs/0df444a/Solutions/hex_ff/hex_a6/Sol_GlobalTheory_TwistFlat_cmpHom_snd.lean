-- Prove2me | solution 1 for GlobalTheory.TwistFlat.cmpHom_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T08:48:53.492367+00:00
-- url     : https://prove2.me/submissions/724ca8d3-bbfd-4cc0-9454-b5177304dcb0

import Mathlib
import Definitions.hex_26.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcR
import Definitions.hex_20.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationDifferenceTrivialBaseChangeIffOverA
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwistFlat
variable {R : Type} [CommRing R] (A : Over (Sp R)) {T : Over (Sp R)} {V : Type} [CommRing V] (φ : Sp V ⟶ T.left)
  (Y : Over (Sp V))
namespace GlobalTheory.TwistFlat
theorem _root_.solution : cmpHom A φ Y ≫ pullback.snd (Y.hom ≫ φ ≫ T.hom) A.hom =
    pullback.snd Y.hom (pullback.snd A.hom (φ ≫ T.hom)) ≫ pullback.fst A.hom (φ ≫ T.hom) :=
  pullback.lift_snd _ _ _
end GlobalTheory.TwistFlat

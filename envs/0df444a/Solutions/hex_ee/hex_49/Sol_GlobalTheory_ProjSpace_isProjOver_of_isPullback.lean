-- Prove2me | solution 1 for GlobalTheory.ProjSpace.isProjOver_of_isPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:57:36.159302+00:00
-- url     : https://prove2.me/submissions/b9371627-e4d3-4968-b66f-d50bd37139f7

import Mathlib
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_2d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsProjByOfIsPullback
import Definitions.hex_60.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverOfIsPullback
import Theorems.hex_8e.hex_a3.Thm_GlobalTheory_AbLaw_Segre_isProjBy_of_isPullback
import Theorems.hex_46.hex_c7.Thm_GlobalTheory_ProjSpace_isProjBy_iff_isProjOver


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG IsProjOver)
open GlobalTheory GlobalTheory.ProjSpace
namespace GlobalTheory.ProjSpace
theorem _root_.solution {R : Type} [CommRing R] {X Y Z : Scheme.{0}} {p : Z ⟶ X} {q : Z ⟶ Y}
    {f : X ⟶ Sp R} {g : Y ⟶ Sp R} (sq : IsPullback p q f g) (hf : IsProjOver f) (hg : IsProjOver g) :
    IsProjOver (p ≫ f) :=
  (isProjBy_iff_isProjOver _).1 (GlobalTheory.AbLaw.Segre.isProjBy_of_isPullback p q sq
    ((isProjBy_iff_isProjOver f).2 hf) ((isProjBy_iff_isProjOver g).2 hg))
end GlobalTheory.ProjSpace

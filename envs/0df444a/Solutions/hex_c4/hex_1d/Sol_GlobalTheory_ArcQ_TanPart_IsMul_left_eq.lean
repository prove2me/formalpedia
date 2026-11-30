-- Prove2me | solution 1 for GlobalTheory.ArcQ.TanPart.IsMul.left_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:48:14.58408+00:00
-- url     : https://prove2.me/submissions/dccf8e0f-8dd8-45ef-b61b-9d4665671376

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_48.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TorusExtensionOverCompleteLocalDvr
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_bb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcPointTangentPart
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames GlobalTheory.Frames.ChgBC
noncomputable section
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.TanPart
variable {B B' Z Z' : Scheme.{0}} {G : Over B} [GrpObj G] {G' : Over B'} [GrpObj G'] {f : B' ⟶ B}
  {φ : G'.left ⟶ G.left}
namespace GlobalTheory.ArcQ.TanPart
namespace IsMul
theorem _root_.solution {a b c : Z ⟶ G.left} (h : IsMul G a b c) {s : Z ⟶ B} (x y : Over.mk s ⟶ G)
    (hx : x.left = a) (hy : y.left = b) : (x * y).left = c := by
  obtain ⟨s', x', y', hx', hy', hc⟩ := h
  obtain rfl : s = s' := ((Over.w x).symm.trans (congrArg (· ≫ G.hom) (hx.trans hx'.symm))).trans (Over.w x')
  rw [(Over.OverMorphism.ext (hx.trans hx'.symm) : x = x'), (Over.OverMorphism.ext (hy.trans hy'.symm) : y = y'), hc]
end IsMul
end GlobalTheory.ArcQ.TanPart

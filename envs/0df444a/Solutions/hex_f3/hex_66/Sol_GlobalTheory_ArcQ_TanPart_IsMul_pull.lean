-- Prove2me | solution 1 for GlobalTheory.ArcQ.TanPart.IsMul.pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:58:06.885026+00:00
-- url     : https://prove2.me/submissions/7d169033-3287-4886-9389-0c6e4d54a583

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_48.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TorusExtensionOverCompleteLocalDvr
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_bb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcPointTangentPart
import Theorems.hex_c4.hex_1d.Thm_GlobalTheory_ArcQ_TanPart_IsMul_left_eq
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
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
theorem _root_.solution (hφ : IsGrpPullback G' G f φ) {a b c : Z ⟶ G'.left} (hb : b ≫ G'.hom = a ≫ G'.hom)
    (hc : c ≫ G'.hom = a ≫ G'.hom) (h : IsMul G (a ≫ φ) (b ≫ φ) (c ≫ φ)) : IsMul G' a b c := by
  let x : Over.mk (a ≫ G'.hom) ⟶ G' := Over.homMk a rfl
  let y : Over.mk (a ≫ G'.hom) ⟶ G' := Over.homMk b hb
  refine ⟨_, x, y, rfl, rfl, hφ.1.hom_ext ?_ ((Over.w (x * y)).trans hc.symm)⟩
  exact (hφ.2 _ x y (pushPt hφ.1.w x) (pushPt hφ.1.w y) rfl rfl).symm.trans (h.left_eq _ _ rfl rfl)
end IsMul
end GlobalTheory.ArcQ.TanPart

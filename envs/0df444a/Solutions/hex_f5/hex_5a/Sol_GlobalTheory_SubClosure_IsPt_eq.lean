-- Prove2me | solution 1 for GlobalTheory.SubClosure.IsPt.eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T10:18:31.256373+00:00
-- url     : https://prove2.me/submissions/7eef57cf-fa6b-4db4-ac23-8cb731acd99d

import Mathlib
import Definitions.hex_af.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineOpenChartCompStructureEqSpMap
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueLiftSpecOfIsLocalizationAway
import Definitions.hex_38.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLeftInverseOfFibrewiseInjectiveStatement
import Definitions.hex_5e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNormalMvPolynomialOfIsNormalStatement
import Definitions.hex_48.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineChartOfLeftInverseMatrixStatement
import Definitions.hex_bf.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsClosedSubschemeOpenPiecesStatement
import Definitions.hex_d2.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteNormalFlatClosureStatement
import Definitions.hex_70.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointsOfClosureInProjectiveSpaceStatement
import Definitions.hex_56.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyClosureOfEmbedding
import Theorems.hex_35.hex_a2.Thm_GlobalTheory_SubClosure_IsPt_exists_eq
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_7f.hex_ff.Thm_GlobalTheory_FlagMod_ev_spMap
import Theorems.hex_27.hex_3e.Thm_GlobalTheory_FlagMod_le_preimage_comp
import Theorems.hex_75.hex_97.Thm_GlobalTheory_FrameCmp_ev_spMap
import Theorems.hex_ee.hex_00.Thm_GlobalTheory_SS_WtRat_ev_spMap
import Theorems.hex_31.hex_97.Thm_GlobalTheory_UnifDifferential_le_preimage_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_VB_IsSplitBy_exists_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.DRFlag GlobalTheory.ProjSpace
open GlobalTheory.FlagMod (ev ev_spMap le_preimage_comp)
open GlobalTheory GlobalTheory.SubClosure
variable {O S S' : Type} [CommRing O] [CommRing S] [CommRing S'] {N : ℕ}
namespace GlobalTheory.SubClosure
namespace IsPt
theorem _root_.solution {q q' : Sp S ⟶ PSpace O N} {v : Fin (N + 1) → S} (h : IsPt q v) (h' : IsPt q' v)
    (e : q ≫ PSpace.str O N = q' ≫ PSpace.str O N) : q = q' := by
  obtain ⟨g, hv, rfl⟩ := h'
  rw [pt_str] at e
  exact (h.exists_eq e).2
end IsPt
end GlobalTheory.SubClosure

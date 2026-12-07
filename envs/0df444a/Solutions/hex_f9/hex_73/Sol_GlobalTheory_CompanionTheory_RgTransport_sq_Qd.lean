-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgTransport.sq_Qd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:38:23.10529+00:00
-- url     : https://prove2.me/submissions/996963da-e022-410e-abec-a0f34b1945eb

import Mathlib
import Definitions.hex_61.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasCharSub
import Definitions.hex_f3.hex_5f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantAntiHomomorphismStatement
import Definitions.hex_87.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviSubspaceInvariantUnderBlocksStatement
import Definitions.hex_92.hex_9c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantBlockEigenvalueStatement
import Definitions.hex_b8.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TensorQuotientQuantumDeterminantEigenStatement
import Definitions.hex_1b.hex_4b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetTransport
import Theorems.hex_13.hex_06.Thm_GlobalTheory_CompanionTheory_RgTransport_Qd_tr
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_41.hex_8a.Thm_Formalism_PairingDivisionLocalBalance_GeV_sub
import Theorems.hex_2e.hex_52.Thm_GlobalTheory_Chamber_IsOrth_sub
import Theorems.hex_53.hex_b4.Thm_GlobalTheory_CompanionTheory_RgTransport_qdet_lin
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_4b.hex_76.Thm_GlobalTheory_NbVec_IntE_sub
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgTransport
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL
variable {n : ℕ}
variable (Y : GMod n) (S1 S2 : Submodule ℂ (Module.Dual ℂ Y.V)) (h1 : ∀ a b, ∀ φ ∈ S1, (Y.E a b).dualMap φ ∈ S1)
  (h2 : ∀ a b, ∀ φ ∈ S2, (Y.E a b).dualMap φ ∈ S2)
namespace GlobalTheory.CompanionTheory.RgTransport
theorem _root_.solution (d : Fin 3 → ℕ) (h : ∑ i, d i = n) (i : Fin 3) (c : ℂ) (x : S1) :
    ∃ y : S1, (y : Module.Dual ℂ Y.V) = (Qd Y d h i c).dualMap x ∧
      Qd (sqMod Y S1 S2 h1 h2) d h i c (sqMk Y S1 S2 h1 h2 x) = sqMk Y S1 S2 h1 h2 y := by
  let Y1 : GMod n := (trMod Y).sub S1 (fun a b φ hφ => h1 b a φ hφ)
  refine ⟨Qd Y1 d h i c x, ?_, ?_⟩
  · have e := qdet_lin (V := S1) S1.subtype (bops Y1 d h i) (bops (trMod Y) d h i) (fun a b x => rfl)
      (c + ((d i : ℂ) - 1) / 2 - (modExp (fun i => Fin (d i)) i : ℂ) / 2) x
    exact e.trans (LinearMap.congr_fun (Qd_tr Y d h i c) (show (trMod Y).V from x.1))
  · exact (qdet_lin (V := S1) (sqMk Y S1 S2 h1 h2) (bops Y1 d h i) (bops (sqMod Y S1 S2 h1 h2) d h i)
      (fun a b x => rfl) _ x).symm
end GlobalTheory.CompanionTheory.RgTransport

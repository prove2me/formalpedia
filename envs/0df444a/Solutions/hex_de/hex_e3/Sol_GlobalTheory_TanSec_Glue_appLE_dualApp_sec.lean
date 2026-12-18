-- Prove2me | solution 1 for GlobalTheory.TanSec.Glue.appLE_dualApp_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T23:54:27.507548+00:00
-- url     : https://prove2.me/submissions/1b1092c4-cd57-4fce-834b-4fcdda8dd833

import Mathlib
import Definitions.hex_a4.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionChart
import Definitions.hex_74.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfIsGrpPullback
import Definitions.hex_ca.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TanEvBaseChange
import Definitions.hex_1f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClsDivPullEqVPull
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentFrameAtFieldPoint
import Theorems.hex_23.hex_bc.Thm_GlobalTheory_TanSec_Glue_appLE_dualApp_secOf_tanMor
import Theorems.hex_e1.hex_19.Thm_GlobalTheory_TanSec_Glue_isIso_theta_om
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open CategoryTheory Limits AlgebraicGeometry NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.TanSec GlobalTheory.TanSec.Glue
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.Conormal GlobalTheory.DualPull
open GlobalTheory.Twist (resM resM_resM resM_self app_resM resM_smul)
open ReciprocityTheory.ChartRestriction.G.Pdiv (specO)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  (Z : LocM.Mdl Y i₀)
namespace GlobalTheory.TanSec.Glue
theorem _root_.solution (a : Fin Z.m) {v : Sp (DualNumber Γ(Z.X, (Z.U a).1)) ⟶ (Y Z.i).t.G.left}
    (hv : IsTanAtG (Y Z.i).t (Z.chart a ≫ Z.π) v) {k : Type} [Field k] (φ : Γ(Z.X, (Z.U a).1) →+* k) {g : Sp k ⟶ Z.X}
    (hg : spMap φ ≫ Z.chart a = g) {y : Sp k ⟶ (Y Z.i).X} (hy : g ≫ Z.π = y)
    (hv' : IsTanAtG (Y Z.i).t y (spMap (Formalism.L2.Pj.dualMap φ) ≫ v)) {V : (Y Z.i).X.Opens} (hV : ⊤ ≤ y ⁻¹ᵁ V)
    (s : Γ(omega (Y Z.i).t.G, V)) {T : Z.X.Opens} (hT : T ≤ (Z.U a).1) (hTV : T ≤ Z.π ⁻¹ᵁ V) (hgT : ⊤ ≤ g ⁻¹ᵁ T) :
    (Scheme.ΓSpecIso (.of k)).hom (g.appLE T ⊤ hgT (dualApp (TanSec.sec Z a v) hT (pullbackSections Z.π _ hTV s))) =
      tanEv (Y Z.i).t hv' hV s :=
  appLE_dualApp_secOf_tanMor (Y Z.i).t φ (Z.chart a) Z.π (isIso_theta_om Z _) hv hg hy hv' hV s
    (hT.trans (chart_image_top Z a).ge) hTV hgT
end GlobalTheory.TanSec.Glue

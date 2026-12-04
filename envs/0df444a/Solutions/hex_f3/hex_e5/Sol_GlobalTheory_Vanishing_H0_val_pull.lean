-- Prove2me | solution 1 for GlobalTheory.Vanishing.H0.val_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:59:56.641634+00:00
-- url     : https://prove2.me/submissions/9d597e1d-56df-4e18-b22b-c1ad87711542

import Mathlib
import Definitions.hex_59.hex_9f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_DivSheaf
import Definitions.hex_40.hex_44.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasiRegularSeqSelfIffLocalizationMaximal
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
import Definitions.hex_27.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CommGroupMulMulEqMulInvMulMulMul
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_ProjSpace_resG_appLE
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.Vanishing
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin
open GlobalTheory.TopForm (le_preimage_inf)
variable {k k' : Type} [CommRing k] [CommRing k'] {Y T : Scheme.{0}}
open GlobalTheory.Vanishing.H0
variable {p : Y ⟶ Sp k} {B : LB Y} {O O' : Y.Opens}
variable {R : Type} [CommRing R]
namespace GlobalTheory.Vanishing.H0
theorem _root_.solution (r : T ⟶ Y) {W : T.Opens} (h : W ≤ r ⁻¹ᵁ O) (x : Sp R ⟶ T) (j : (B.pull r).ι)
    (hW : ⊤ ≤ x ⁻¹ᵁ W) (hj : ⊤ ≤ x ⁻¹ᵁ (B.pull r).U j) (hO : ⊤ ≤ (x ≫ r) ⁻¹ᵁ O)
    (hi : ⊤ ≤ (x ≫ r) ⁻¹ᵁ B.U (j PUnit.unit)) (f : H0 p B O) :
    val x j hW hj (pull r h f) = val (x ≫ r) (j PUnit.unit) hO hi f := by
  have e := Scheme.Hom.appLE_comp_appLE x r (O ⊓ B.U (j PUnit.unit)) (W ⊓ (B.pull r).U j) ⊤
    ((inf_le_inf_right _ h).trans (pull_inf_le r O j)) (le_preimage_inf hW hj)
  refine (congrArg (evalPt x _ (le_preimage_inf hW hj)) (resG_appLE r (pull_inf_le r O j)
    (inf_le_inf_right _ h) (f.loc _))).trans ?_
  exact congrArg (fun g => (g ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom).hom (f.loc _)) e
end GlobalTheory.Vanishing.H0

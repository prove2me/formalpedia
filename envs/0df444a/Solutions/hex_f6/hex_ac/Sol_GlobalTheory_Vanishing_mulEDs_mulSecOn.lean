-- Prove2me | solution 1 for GlobalTheory.Vanishing.mulEDs_mulSecOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:28:23.921615+00:00
-- url     : https://prove2.me/submissions/1341ba0a-cdd8-4a47-a913-69d6ffe9e5e2

import Mathlib
import Definitions.hex_ce.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasiRegularSeqOfIsFreeGen
import Definitions.hex_ab.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiRegularAlongOfEtale
import Theorems.hex_86.hex_35.Thm_GlobalTheory_Vanishing_germ_mulEDs
import Theorems.hex_fb.hex_db.Thm_GlobalTheory_Adelic_ideal_cutIdeal
import Theorems.hex_82.hex_94.Thm_GlobalTheory_Adelic_mem_support_cutIdeal
import Theorems.hex_6e.hex_06.Thm_GlobalTheory_Cartier_ext_germ
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_f5.hex_4a.Thm_ReciprocityTheory_AnForm_R_ds_stalkId_eq_map
import Theorems.hex_a8.hex_4d.Thm_ReciprocityTheory_AnForm_R_mem_support_iff_stalkId
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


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
open ReciprocityTheory.AnForm.R (ds_stalkId_eq_map mem_support_iff_stalkId)
open ReciprocityTheory.AnForm.R.FinalTheorems (stalkId)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin
open GlobalTheory.TopForm (le_preimage_inf)
open GlobalTheory.Adelic (cutIdeal ideal_cutIdeal mem_support_cutIdeal)
open H0
variable {k : Type} [CommRing k] {Y T : Scheme.{0}}
variable {p : Y ⟶ Sp k} {D : ℕ} [SmoothOfRelativeDimension D p] (K : CanonLB p D) {L A B : LB Y}
  (hL : L.IsLB) (hA : A.IsLB) (hB : B.IsLB) (s : Fin D → L.Sec)
variable (hS : Etale ((cutIdeal hL s).subschemeι ≫ p))
variable {n l : ℤ} {O : Y.Opens}
variable (e : (LB.div A (tw B L D)).Sec)
variable (he : SuppIn (nonzeroLocus e) (cutIdeal hL s))
namespace GlobalTheory.Vanishing
theorem _root_.solution (w : L.Sec) (h : n + 1 = l) (g : sectionsOnClosedSubscheme p (tw B L n) (cutIdeal hL s)) :
    mulEDs K hL hA hB s hS l e he (mulSecOn hB hL w h g) =
      mulSecOn (isLB_tens K.isLB hA) hL w h (mulEDs K hL hA hB s hS n e he g) :=
  ext_germ fun z _ => by
    obtain ⟨⟨i, a, b, j⟩, ⟨ha, -⟩, h', -⟩ :=
      (quotChart K.isLB hA hB hL (n := n) (d := 0) rfl).cover ((cutIdeal hL s).subschemeι z)
    obtain ⟨⟨hi, hb⟩, hj⟩ := mem_tw_U.1 h'
    refine ⟨_, _, (germ_mulEDs K hL hA hB s hS e he _ z i a b j hi ha hb hj).trans ?_⟩
    refine (congrArg (_ * ·) (((oneChart hB hL h).pull _).germ_mul _ g (b, j) z _ (mem_pull.2 hj)
      (mem_pull.2 (mem_tw_U.2 ⟨hb, hj⟩)) _)).trans ((mul_left_comm _ _ _).trans (Eq.symm ?_))
    exact (((oneChart (isLB_tens K.isLB hA) hL h).pull _).germ_mul _ _ ((i, a), j) z _
      (mem_pull.2 hj) _ _).trans
      (congrArg (_ * ·) (germ_mulEDs K hL hA hB s hS e he _ z i a b j hi ha hb hj))
end GlobalTheory.Vanishing

-- Prove2me | solution 1 for GlobalTheory.Vanishing.valOn_mulSecOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:05:57.812625+00:00
-- url     : https://prove2.me/submissions/fd7faee7-17a1-4802-ae56-e4287de9b9cd

import Mathlib
import Definitions.hex_ce.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasiRegularSeqOfIsFreeGen
import Definitions.hex_ab.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiRegularAlongOfEtale
import Theorems.hex_fb.hex_db.Thm_GlobalTheory_Adelic_ideal_cutIdeal
import Theorems.hex_82.hex_94.Thm_GlobalTheory_Adelic_mem_support_cutIdeal
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_f5.hex_4a.Thm_ReciprocityTheory_AnForm_R_ds_stalkId_eq_map
import Theorems.hex_a8.hex_4d.Thm_ReciprocityTheory_AnForm_R_mem_support_iff_stalkId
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
open ReciprocityTheory.AnForm.R (ds_stalkId_eq_map mem_support_iff_stalkId)
open ReciprocityTheory.AnForm.R.FinalTheorems (stalkId)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin
open GlobalTheory.TopForm (le_preimage_inf)
open GlobalTheory.Adelic (cutIdeal ideal_cutIdeal mem_support_cutIdeal)
open H0
variable {k : Type} [CommRing k] {Y T : Scheme.{0}}
variable {p : Y ⟶ Sp k} {L M : LB Y} (hM : M.IsLB) (hL : L.IsLB) {O : Y.Opens}
  {I : Y.IdealSheafData} {n l : ℤ} {a b : ℕ} {ι : Type}
namespace GlobalTheory.Vanishing
theorem _root_.solution {R : Type} [CommRing R] (w : L.Sec) (h : n + 1 = l) (g : sectionsOnClosedSubscheme p (tw M L n) I)
    (x : Sp R ⟶ I.subscheme) (i : M.ι) (j : L.ι) (hj : ⊤ ≤ (x ≫ I.subschemeι) ⁻¹ᵁ L.U j)
    (h₁ : ⊤ ≤ (x ≫ I.subschemeι) ⁻¹ᵁ (tw M L n).U (twIdx n i j))
    (h₂ : ⊤ ≤ (x ≫ I.subschemeι) ⁻¹ᵁ (tw M L l).U (twIdx l i j)) :
    valOn x (twIdx l i j) h₂ (mulSecOn hM hL w h g) =
      evalPt (x ≫ I.subschemeι) _ hj (w.f j) * valOn x (twIdx n i j) h₁ g :=
  (valOn_mul (oneChart hM hL h) _ g (i, j) x hj h₁ h₂).trans
    (congrArg (· * _) (valOn_secOn x j hj w))
end GlobalTheory.Vanishing

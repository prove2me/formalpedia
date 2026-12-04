-- Prove2me | solution 1 for GlobalTheory.Vanishing.mulMono_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:11:47.51958+00:00
-- url     : https://prove2.me/submissions/aa56bb79-9fc7-4889-ad3c-458dba0c7ff0

import Mathlib
import Definitions.hex_ce.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasiRegularSeqOfIsFreeGen
import Definitions.hex_ab.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiRegularAlongOfEtale
import Theorems.hex_64.hex_a4.Thm_GlobalTheory_Vanishing_germ_mulSec
import Theorems.hex_8b.hex_e1.Thm_GlobalTheory_Vanishing_tw_ext
import Theorems.hex_fb.hex_db.Thm_GlobalTheory_Adelic_ideal_cutIdeal
import Theorems.hex_82.hex_94.Thm_GlobalTheory_Adelic_mem_support_cutIdeal
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_f5.hex_4a.Thm_ReciprocityTheory_AnForm_R_ds_stalkId_eq_map
import Theorems.hex_a8.hex_4d.Thm_ReciprocityTheory_AnForm_R_mem_support_iff_stalkId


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
theorem _root_.solution (s : ι → L.Sec) (α : MonoDeg ι a) (β : MonoDeg ι (a + 1)) (i : ι)
    (e : β.1 = α.1 + Finsupp.single i 1) {l' : ℤ} (h : n + a = l) (h' : l + 1 = l')
    (h'' : n + (a + 1 : ℕ) = l') (m : H0 p (tw M L n) O) :
    mulMono hM hL s β h'' m = mulSec hM hL (s i) h' (mulMono hM hL s α h m) :=
  tw_ext hM hL fun c j y hy hc hj => by
    rw [germ_mulMono _ _ _ _ _ _ _ _ _ _ hc hj, germ_mulSec _ _ _ _ _ _ _ _ _ hc hj,
      germ_mulMono _ _ _ _ _ _ _ _ _ _ hc hj, e, monoVal_add, monoVal_single, pow_one]
    ring
end GlobalTheory.Vanishing

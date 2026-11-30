-- Prove2me | solution 1 for GlobalTheory.exists_sec_nonzeroLocus_eq_basicOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:11:52.287686+00:00
-- url     : https://prove2.me/submissions/d914cc3e-5f3f-4cff-98ef-d81aa65aea48

import Mathlib
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Theorems.hex_b1.hex_09.Thm_GlobalTheory_exists_sec_eq_pow_mul
import Theorems.hex_64.hex_aa.Thm_GlobalTheory_LBGerm_gs_pow
import Theorems.hex_d1.hex_13.Thm_GlobalTheory_LBGerm_mem_secOn_of_germ
import Theorems.hex_ad.hex_f8.Thm_GlobalTheory_exists_chart_of_mem_nonzeroLocus
import Theorems.hex_7f.hex_76.Thm_GlobalTheory_mem_nonzeroLocus_iff_powFn
import Theorems.hex_c8.hex_af.Thm_GlobalTheory_nonzeroLocus_secCast
import Theorems.hex_50.hex_54.Thm_GlobalTheory_nonzeroLocus_secMul
import Theorems.hex_c4.hex_f3.Thm_GlobalTheory_nonzeroLocus_secOfFn
import Theorems.hex_cd.hex_98.Thm_GlobalTheory_nonzeroLocus_secOfPowOne
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X : Scheme.{0}}
variable {L : LB X} {m n : ℕ}
namespace GlobalTheory
theorem _root_.solution [CompactSpace X] [QuasiSeparatedSpace X] (hL : L.IsLB) (r : Γ(X, ⊤))
    (i : L.ι) (hr : X.basicOpen r ≤ L.U i) : ∃ u : L.Sec, nonzeroLocus u = X.basicOpen r := by
  have hs := nonzeroLocus_secOfFn hL r
  have le : ∀ J : PUnit → L.ι, nonzeroLocus (secOfFn L r) ⊓ powChart L J ≤ L.U (J PUnit.unit) ⊓ L.U i :=
    fun J y hy => ⟨mem_powChart.1 hy.2, hr (hs.le hy.1)⟩
  have hg : ∀ (J : PUnit → L.ι) (y : X), y ∈ nonzeroLocus (secOfFn L r) ⊓ powChart L J →
      gs (𝟙 X) y _ (resG X (le J) (L.g (J PUnit.unit) i).val) =
        (gm (𝟙 X) y (L.U (J PUnit.unit) ⊓ L.U i) (L.g (J PUnit.unit) i)).val := fun J y hy =>
    (gs_res (𝟙 X) y _ hy _).trans (gs_unit (𝟙 X) y _ (le J hy) _)
  obtain ⟨N, hN⟩ := exists_sec_eq_pow_mul (m := 1) hL (secOfFn L r) (fun J => resG X (le J) (L.g (J PUnit.unit) i).val)
    (mem_secOn_of_germ (M := lbPow L 1) _ fun y J J' h hJ hJ' => by
      rw [gm_lbPow_g 1 (𝟙 X) y J J' hJ hJ', pow_one]
      refine (hg J y ⟨h, hJ⟩).trans (Eq.trans ?_ (congrArg _ (hg J' y ⟨h, hJ'⟩)).symm)
      rw [← Units.val_mul, gm_cocycle hL (𝟙 X) y (mem_powChart.1 hJ) (mem_powChart.1 hJ') (hr (hs.le h))])
  obtain ⟨u, hu⟩ := hN N le_rfl
  refine ⟨secOfPowOne (secCast (by simp) (secMul u (secOfFn L r))), ?_⟩
  rw [nonzeroLocus_secOfPowOne, nonzeroLocus_secCast, nonzeroLocus_secMul, ← hs, inf_eq_right]
  intro y h
  obtain ⟨J, hJ⟩ : ∃ J, y ∈ powChart L J := exists_chart_of_mem_nonzeroLocus h
  have hy : y ∈ nonzeroLocus (secOfFn L r) ⊓ powChart L J := ⟨h, hJ⟩
  have e := congrArg (gs (𝟙 X) y _) (hu J)
  rw [gs_res _ y _ hy, gs_mul _ y _ hy, gs_pow _ y _ hy, gs_res _ y _ hy, hg J y hy] at e
  rw [mem_nonzeroLocus_iff_powFn u hJ, e]
  exact (((mem_nonzeroLocus_iff_powFn _ hJ).1 h).pow N).mul (Units.isUnit _)
end GlobalTheory

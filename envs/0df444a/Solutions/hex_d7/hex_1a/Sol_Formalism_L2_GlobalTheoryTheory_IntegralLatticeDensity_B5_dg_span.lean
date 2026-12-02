-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.dg_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:15:49.618764+00:00
-- url     : https://prove2.me/submissions/517ac43d-c05e-43bf-8ba9-4d273e828dc8

import Definitions.hex_1f.hex_57.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ComplexMultiplication_UniqInvOfLat
import Definitions.hex_95.hex_36.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_EpsteinZeta_Jacobi
import Definitions.hex_4e.hex_2e.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_LatOfDiscrHolds
import Theorems.hex_c6.hex_c1.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_dg_discr_cyc
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
open NumberField Classical
open Formalism.BasicNotions (D7)
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity (IsLat jL Uniformization CMTransitive)
open Formalism.MainNotions.TaylorLogMetric (lamOf)
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
theorem _root_.solution (Λ : AddSubgroup ℂ) (h : Formalism.MainNotions.TaylorLogMetric.discr Λ ≠ 0) {r : ℝ} (hr : 0 < r)
    (H : ∀ w ∈ Λ, ‖w‖ < r → w = 0) : Submodule.span ℝ (Λ : Set ℂ) = ⊤ := by
  by_contra htop
  by_cases hb : ∀ w ∈ Λ, w = 0
  · apply h
    have : Λ = AddSubgroup.zmultiples 0 := by
      ext w
      simp only [AddSubgroup.zmultiples_zero_eq_bot, AddSubgroup.mem_bot]
      exact ⟨hb w, fun hw => hw ▸ Λ.zero_mem⟩
    rw [this]; exact dg_discr_cyc 0
  push Not at hb
  obtain ⟨w0, hw0, hw0ne⟩ := hb
  have hline : ∀ w ∈ Λ, ∃ t : ℝ, w = (t : ℂ) * w0 := by
    intro w hw
    by_contra hno
    push Not at hno
    apply htop
    have hli : LinearIndependent ℝ ![w0, w] := by
      rw [LinearIndependent.pair_iff' hw0ne]
      intro a ha
      exact hno a (by rw [← ha, Complex.real_smul])
    have := hli.span_eq_top_of_card_eq_finrank' (by simp [Complex.finrank_real_complex])
    rw [eq_top_iff, ← this]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hw0
    · exact hw
  let φ : ℝ →+ ℂ :=
    { toFun := fun t => (t : ℂ) * w0
      map_zero' := by simp
      map_add' := fun a b => by push_cast; ring }
  set A : AddSubgroup ℝ := Λ.comap φ with hA
  have hn0 : 0 < ‖w0‖ := norm_pos_iff.mpr hw0ne
  have hdis : Disjoint (A : Set ℝ) (Set.Ioo 0 (r / ‖w0‖)) := by
    rw [Set.disjoint_left]
    intro t ht hto
    have hmem : (t : ℂ) * w0 ∈ Λ := ht
    have hnorm : ‖(t : ℂ) * w0‖ < r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hto.1]
      have := hto.2
      rwa [lt_div_iff₀ hn0] at this
    have := H _ hmem hnorm
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hto.1.ne' (by exact_mod_cast h1)
    · exact hw0ne h1
  obtain ⟨b, hbA⟩ := AddSubgroup.cyclic_of_isolated_zero (div_pos hr hn0) hdis
  apply h
  have hbmem : (b : ℂ) * w0 ∈ Λ := by
    have : b ∈ A := by rw [hbA]; exact AddSubgroup.subset_closure rfl
    exact this
  have : Λ = AddSubgroup.zmultiples ((b : ℂ) * w0) := by
    ext w
    constructor
    · intro hw
      obtain ⟨t, rfl⟩ := hline w hw
      have htA : t ∈ A := hw
      rw [hbA, ← AddSubgroup.zmultiples_eq_closure, AddSubgroup.mem_zmultiples_iff] at htA
      obtain ⟨n, rfl⟩ := htA
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n, by simp [zsmul_eq_mul]; ring⟩
    · intro hw
      obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hw
      exact Λ.zsmul_mem hbmem n
  rw [this]; exact dg_discr_cyc _
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5

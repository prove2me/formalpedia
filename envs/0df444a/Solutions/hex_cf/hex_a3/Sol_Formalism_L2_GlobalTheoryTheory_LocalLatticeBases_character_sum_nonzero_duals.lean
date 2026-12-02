-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.character_sum_nonzero_duals
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T13:09:43.339193+00:00
-- url     : https://prove2.me/submissions/5bc67b2a-07df-44e9-8a64-a944f6fb9a6b

import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_7a.hex_04.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondPreservesForms
import Definitions.hex_fc.hex_b1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondCommDistinctPlaces
import Definitions.hex_eb.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusIdentitiesNoKernelOfClauses
import Definitions.hex_ca.hex_23.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrameTranslate
import Definitions.hex_dd.hex_c5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_EqOneOfCoprimeTorsionTwoPrimes
import Definitions.hex_d3.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfHeckeRamified
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Classical Finset
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution {k M V : Type} [Field k] [Fintype k] [DecidableEq k] [AddCommGroup M] [Module k M] [Fintype (Module.Dual k M)]
    [AddCommGroup V] [Module ℂ V] (ψ : AddChar k ℂ) (te : M) (Tg : Module.Dual k M → V)
    (hZ : ∀ g : Module.Dual k M, g ≠ 0 → ∑ a : kˣ, Tg ((a : k) • g) = 0) :
    ∑ g ∈ Finset.univ.filter (fun g : Module.Dual k M => g ≠ 0), ψ (g te) • Tg g =
      ∑ g ∈ Finset.univ.filter (fun g : Module.Dual k M => g te = 1), ∑ a : kˣ, ψ (a : k) • Tg ((a : k) • g) := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun g : Module.Dual k M => g te = 0)]
  set S0 := (Finset.univ.filter (fun g : Module.Dual k M => g ≠ 0)).filter (fun g => g te = 0) with hS0
  have hmem0 : ∀ g, g ∈ S0 ↔ g ≠ 0 ∧ g te = 0 := by
    intro g; simp [hS0]
  have hZ0 : ∑ g ∈ S0, ψ (g te) • Tg g = 0 := by
    have e1 : ∑ g ∈ S0, ψ (g te) • Tg g = ∑ g ∈ S0, Tg g := by
      refine Finset.sum_congr rfl (fun g hg => ?_)
      rw [((hmem0 g).1 hg).2, AddChar.map_zero_eq_one, one_smul]
    rw [e1]
    have e2 : ∀ a : kˣ, ∑ g ∈ S0, Tg ((a : k) • g) = ∑ g ∈ S0, Tg g := by
      intro a
      refine Finset.sum_nbij' (fun g => (a : k) • g) (fun g => ((a⁻¹ : kˣ) : k) • g) ?_ ?_ ?_ ?_ ?_
      · intro g hg
        obtain ⟨h1, h2⟩ := (hmem0 g).1 hg
        exact (hmem0 _).2 ⟨smul_ne_zero (Units.ne_zero a) h1, by simp [h2]⟩
      · intro g hg
        obtain ⟨h1, h2⟩ := (hmem0 g).1 hg
        exact (hmem0 _).2 ⟨smul_ne_zero (Units.ne_zero _) h1, by simp [h2]⟩
      · intro g _; simp [smul_smul]
      · intro g _; simp [smul_smul]
      · intro g _; rfl
    have e3 : ∑ a : kˣ, ∑ g ∈ S0, Tg ((a : k) • g) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero (fun g hg => hZ g ((hmem0 g).1 hg).1)
    have e4 : ((Fintype.card kˣ : ℕ) : ℂ) • ∑ g ∈ S0, Tg g = 0 := by
      rw [Nat.cast_smul_eq_nsmul, ← Finset.card_univ, ← Finset.sum_const, ← e3]
      exact Finset.sum_congr rfl (fun a _ => (e2 a).symm)
    have hne : ((Fintype.card kˣ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have := congrArg (fun x => (((Fintype.card kˣ : ℕ) : ℂ))⁻¹ • x) e4
    simpa [smul_smul, inv_mul_cancel₀ hne] using this
  rw [hZ0, zero_add]
  rw [← Finset.sum_product' (f := fun g (a : kˣ) => ψ (a : k) • Tg ((a : k) • g))]
  symm
  refine Finset.sum_bij' (fun p _ => (p.2 : k) • p.1)
    (fun g hg => ((g te)⁻¹ • g, Units.mk0 (g te) (Finset.mem_filter.1 hg).2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have h1 : p.1 te = 1 := (Finset.mem_filter.1 (Finset.mem_product.1 hp).1).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.smul_apply, smul_eq_mul, h1, mul_one]
    exact ⟨smul_ne_zero (Units.ne_zero _) (fun h0 => by rw [h0, LinearMap.zero_apply] at h1; exact zero_ne_one h1),
      Units.ne_zero _⟩
  · intro g hg
    have h0 : g te ≠ 0 := (Finset.mem_filter.1 hg).2
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true, LinearMap.smul_apply,
      smul_eq_mul]
    exact inv_mul_cancel₀ h0
  · intro p hp
    have h1 : p.1 te = 1 := (Finset.mem_filter.1 (Finset.mem_product.1 hp).1).2
    have e : ((p.2 : k) • p.1) te = p.2 := by simp [h1]
    ext1
    · simp only [e, smul_smul, inv_mul_cancel₀ (Units.ne_zero p.2), one_smul]
    · ext; simp [e]
  · intro g hg
    have h0 : g te ≠ 0 := (Finset.mem_filter.1 hg).2
    simp [smul_smul, mul_inv_cancel₀ h0]
  · intro p hp
    have h1 : p.1 te = 1 := (Finset.mem_filter.1 (Finset.mem_product.1 hp).1).2
    simp [h1]
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases

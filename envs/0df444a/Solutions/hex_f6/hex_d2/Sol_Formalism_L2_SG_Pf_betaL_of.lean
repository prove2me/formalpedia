-- Prove2me | solution 1 for Formalism.L2.SG.Pf.betaL_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:47:43.593959+00:00
-- url     : https://prove2.me/submissions/e6c06927-1be1-417e-9b3f-9e96307657dd

import Definitions.hex_69.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Corank
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
import Definitions.hex_19.hex_23.Def_Lemmata_GeneralBFactThirdForm_Imports
import Definitions.hex_ee.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ReHermitianCombinationNonpos
import Theorems.hex_f7.hex_b0.Thm_Formalism_L2_SG_Pf_quot_fix
import Theorems.hex_6f.hex_e6.Thm_Formalism_L2_SG_Pf_mem_orth_iff_bl
import Theorems.hex_09.hex_c1.Thm_Formalism_L2_SG_Pf_orth_anti
import Theorems.hex_cb.hex_0c.Thm_Formalism_L2_SG_Pf_flag_X_le
import Theorems.hex_b2.hex_81.Thm_Formalism_L2_SG_Pf_flag_z_orth
import Theorems.hex_2a.hex_af.Thm_Formalism_L2_SG_Pf_Xa_self
import Theorems.hex_b6.hex_47.Thm_Formalism_L2_SG_Pf_orth_map_bl
import Theorems.hex_8b.hex_49.Thm_Formalism_L2_SG_Pf_map_eq_of_iff
import Theorems.hex_24.hex_17.Thm_Formalism_L2_SG_Pf_coe_smul_eq
import Theorems.hex_0a.hex_71.Thm_Formalism_L2_SG_Pf_xlam_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_89.hex_78.Thm_Formalism_L2_SG_Corank_tu_ne_zero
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Corank
namespace Formalism.L2.SG.Pf
theorem _root_.solution (D : D7) (u u' : D.what₂.Word) (hI : IotaLift D u u') (hP : PosW D) : BetaL D u u' := by
  intro _ F0 Λ hΛ x y _ _ β₁ β₂ hp₁ hp₂ v hv
  haveI : Submodule.IsLattice D.host.E Λ := hΛ.2.1.1
  obtain ⟨⟨hiso₁, hΛ₁⟩, hfl₁, hz₁, hι₁⟩ := hp₁
  obtain ⟨⟨hiso₂, hΛ₂⟩, hfl₂, hz₂, hι₂⟩ := hp₂
  have i₁ : ∀ a b, (VS D).hT (β₁ a) (β₁ b) = (VS D).hT a b := hiso₁
  have i₂ : ∀ a b, (VS D).hT (β₂ a) (β₂ b) = (VS D).hT a b := hiso₂
  set δ : (VS D).V ≃ₗ[D.host.E] (VS D).V := β₁.trans β₂.symm with hδdef
  have hβδ : ∀ w, β₂ (δ w) = β₁ w := fun w => by simp [hδdef]
  have iδ : ∀ a b, (VS D).hT (δ a) (δ b) = (VS D).hT a b := fun a b => by
    rw [← i₂ (δ a) (δ b), hβδ, hβδ, i₁]

  have hΛmem : ∀ β : (VS D).V ≃ₗ[D.host.E] (VS D).V, Formalism.HermitianLatticesTheory.gmap β Λ = Λ → ∀ w, β w ∈ Λ ↔ w ∈ Λ := by
    intro β hβ w
    constructor
    · intro hw
      rw [← hβ] at hw
      obtain ⟨y', hy', hyw⟩ := hw
      have : y' = w := β.injective hyw
      exact this ▸ hy'
    · intro hw
      rw [← hβ]
      exact Submodule.mem_map_of_mem hw
  have hδΛ : ∀ w, δ w ∈ Λ ↔ w ∈ Λ := fun w => by
    rw [← hΛmem β₂ hΛ₂, hβδ, hΛmem β₁ hΛ₁]

  set X' : Submodule D.host.E (VS D).V := x.1.fl.X with hX'def
  set Xp : Submodule D.host.E (VS D).V := x.1.fl.Xplus with hXpdef
  set W0 : Submodule D.host.E (VS D).V := orth (VS D) Xp with hW0def
  have hX₁ : X'.map (β₁ : (VS D).V →ₗ[D.host.E] (VS D).V) = y.1.fl.X := by
    have := hfl₁ D.R.rS
    simpa [Xflag, Xa_self] using this
  have hX₂ : X'.map (β₂ : (VS D).V →ₗ[D.host.E] (VS D).V) = y.1.fl.X := by
    have := hfl₂ D.R.rS
    simpa [Xflag, Xa_self] using this
  have hδX' : ∀ w, δ w ∈ X' ↔ w ∈ X' := fun w => by
    rw [← mem_of_map_eq hX₂, hβδ, mem_of_map_eq hX₁]
  have hδXm : X'.map (δ : (VS D).V →ₗ[D.host.E] (VS D).V) = X' := map_eq_of_iff hδX'
  have hδz : δ x.1.fl.z = x.1.fl.z := by
    apply β₂.injective
    rw [hβδ, hz₁, hz₂]
  have hδXp : Xp.map (δ : (VS D).V →ₗ[D.host.E] (VS D).V) = Xp := by
    rw [hXpdef, FlagG.Xplus, Submodule.map_sup, Submodule.map_span, Set.image_singleton]
    simp only [LinearEquiv.coe_coe, hδz]
    rw [← hX'def, hδXm]
  have hδW : W0.map (δ : (VS D).V →ₗ[D.host.E] (VS D).V) = W0 := by
    rw [hW0def, orth_map_bl iδ, hδXp]
  have hXW : X' ≤ W0 := flag_X_le x.1.fl
  have hXXp : X' ≤ Xp := le_sup_left
  have hW0L : W0 ≤ orth (VS D) X' := orth_anti hXXp
  have hR : ∀ a ∈ W0, ∀ b ∈ X', (VS D).hT a b = 0 := fun a ha b hb =>
    (VS D).herm.eq_iff.1 ((mem_orth_iff_bl.1 ha) b (hXXp hb))
  have hL : ∀ a ∈ X', ∀ b ∈ W0, (VS D).hT a b = 0 := fun a ha b hb =>
    (mem_orth_iff_bl.1 hb) a (hXXp ha)

  have hTpos : 0 < Tu D u' := (D.mem u').A.T_prime.pos
  have hpos : ∀ w ∈ W0, w ∉ X' → 0 < Algebra.trace ℚ D.host.E ((VS D).hT w w) :=
    fun w hw hwX => hP (Tu D u') hTpos x.1.fl w hw hwX

  have hadm : XLam Λ (lf D F0) ≤ Ideal.span {((gS D : ℕ) : 𝓞 D.host.E)} • Λ ⊔ XLam Λ x.1 :=
    xlam_le Λ (gS D) (lf D F0) x.1 hΛ.2.1.2.2.2 x.2.2.2.1 x.2.2.1
  have hstep : ∀ w ∈ W0, w ∈ Λ → ∃ a ∈ W0, a ∈ Λ ∧
      δ w - w - ((D.host.g 0 * D.host.g 1 : ℕ) : 𝓞 D.host.E) • a ∈ X' := by
    intro w hwW hwΛ
    have hwL : w ∈ Lrep Λ x.1 := ⟨hwΛ, hW0L hwW⟩
    obtain ⟨l, hl, hlw⟩ := hI F0 Λ hΛ x w hwL
    have h1 : l - β₁ w ∈ NgX Λ (gS D) (lf D F0) y.1 := (hι₁ w hwL l hl).1 hlw
    have hδwW : δ w ∈ W0 := (mem_of_map_eq hδW w).2 hwW
    have hδwL : δ w ∈ Lrep Λ x.1 := ⟨(hδΛ w).2 hwΛ, hW0L hδwW⟩
    have h2 : l - δ w ∈ NgX Λ (gS D) (lf D F0) x.1 := (hι₂ (δ w) hδwL l hl).2 (by rw [hβδ]; exact h1)
    have h3 : δ w - w ∈ NgX Λ (gS D) (lf D F0) x.1 := by
      have := sub_mem hlw h2
      rwa [show l - w - (l - δ w) = δ w - w by abel] at this
    have h4 : NgX Λ (gS D) (lf D F0) x.1 ≤ Ideal.span {((gS D : ℕ) : 𝓞 D.host.E)} • Λ ⊔ XLam Λ x.1 :=
      sup_le (sup_le le_sup_left hadm) le_sup_right
    obtain ⟨p, hp, c, hc, hpc⟩ := Submodule.mem_sup.1 (h4 h3)
    rw [Submodule.ideal_span_singleton_smul] at hp
    obtain ⟨a, haΛ, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hp
    have hcX : c ∈ X' := hc.2
    have hga : ((gS D : ℕ) : 𝓞 D.host.E) • a ∈ W0 := by
      have : ((gS D : ℕ) : 𝓞 D.host.E) • a = δ w - w - c := by rw [← hpc]; abel
      rw [this]
      exact sub_mem (sub_mem hδwW hwW) (hXW hcX)
    have hg0 : ((gS D : ℕ) : D.host.E) ≠ 0 := by
      have h0 := (D.host.g_prime 0).ne_zero
      have h1' := (D.host.g_prime 1).ne_zero
      simp only [gS]
      exact_mod_cast Nat.mul_ne_zero h0 h1'
    have haW : a ∈ W0 := by
      have : a = ((gS D : ℕ) : D.host.E)⁻¹ • (((gS D : ℕ) : 𝓞 D.host.E) • a) := by
        rw [← coe_smul_eq (S := VS D), smul_smul]
        push_cast
        rw [inv_mul_cancel₀ hg0, one_smul]
      rw [this]
      exact W0.smul_mem _ hga
    refine ⟨a, haW, haΛ, ?_⟩
    have : δ w - w - ((D.host.g 0 * D.host.g 1 : ℕ) : 𝓞 D.host.E) • a = c := by
      rw [← hpc]
      simp only [gS]
      abel
    rw [this]
    exact hcX
  have hfix := quot_fix (VS D).hT (VS D).herm W0 X' hR hL hpos Λ δ iδ hδΛ hδW hδXm
    (D.host.g_prime 0) (D.host.g_prime 1) D.host.g_ne hstep

  have hzz : (VS D).hT x.1.fl.z x.1.fl.z ≠ 0 := by
    rw [x.1.fl.z_norm]
    exact neg_ne_zero.2 (tu_ne_zero u')
  set c : D.host.E := (VS D).hT x.1.fl.z v / (VS D).hT x.1.fl.z x.1.fl.z with hc
  have hv0 : v - c • x.1.fl.z ∈ W0 := by
    rw [hW0def, mem_orth_iff_bl]
    intro q hq
    obtain ⟨q1, hq1, q2, hq2, rfl⟩ := Submodule.mem_sup.1 hq
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hq2
    have hv' := mem_orth_iff_bl.1 hv
    have e1 : (VS D).hT q1 (v - c • x.1.fl.z) = 0 := by
      rw [map_sub, map_smul, hv' q1 hq1, flag_z_orth x.1.fl q1 hq1]
      simp
    have e2 : (VS D).hT x.1.fl.z (v - c • x.1.fl.z) = 0 := by
      rw [map_sub, map_smul, hc, smul_eq_mul, div_mul_cancel₀ _ hzz, sub_self]
    rw [map_add, LinearMap.add_apply, e1, LinearMap.map_smulₛₗ, LinearMap.smul_apply, e2]
    simp
  have hδv : δ v - v ∈ X' := by
    have h0 := hfix _ hv0
    have : δ (v - c • x.1.fl.z) - (v - c • x.1.fl.z) = δ v - v := by
      rw [map_sub, map_smul, hδz]
      abel
    rwa [this] at h0
  have hfin : β₂ (δ v - v) ∈ y.1.fl.X := (mem_of_map_eq hX₂ _).2 hδv
  rw [map_sub, hβδ] at hfin
  exact hfin
end Formalism.L2.SG.Pf

-- Prove2me | solution 1 for Formalism.L2.SG.Pf.quot_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:39:23.687058+00:00
-- url     : https://prove2.me/submissions/3bab9147-f9d0-4e1e-9fcb-4e1cf74704fd

import Definitions.hex_69.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Corank
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
import Definitions.hex_19.hex_23.Def_Lemmata_GeneralBFactThirdForm_Imports
import Definitions.hex_ee.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ReHermitianCombinationNonpos
import Theorems.hex_fe.hex_ca.Thm_Formalism_L2_SG_Pf_qForm_mk
import Theorems.hex_55.hex_71.Thm_Formalism_L2_SG_Pf_qForm_isSymm
import Theorems.hex_90.hex_55.Thm_Formalism_L2_SG_Pf_qEquiv_mk
import Theorems.hex_04.hex_b3.Thm_Formalism_L2_SG_Pf_mem_qLat
import Theorems.hex_fd.hex_08.Thm_Formalism_L2_SG_Pf_qLat_isLattice
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_56.hex_21.Thm_Formalism_L2_Col_isOfFinOrder_of_isom
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_b2.hex_ca.Thm_Formalism_L2_SG_LemmaN_exists_prime_over
import Theorems.hex_11.hex_f7.Thm_Formalism_L2_SG_LemmaN_lemmaNcGlob_of_exists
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
variable {E V : Type} [Field E] [NumberField E] [StarRing E] [AddCommGroup V] [Module E V]
  [FiniteDimensional E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
namespace Formalism.L2.SG.Pf
theorem _root_.solution (h : V →ₗ⋆[E] V →ₗ[E] E) (hs : h.IsSymm) (W X : Submodule E V)
    (hR : ∀ x ∈ W, ∀ y ∈ X, h x y = 0) (hL : ∀ x ∈ X, ∀ y ∈ W, h x y = 0)
    (hpos : ∀ w ∈ W, w ∉ X → 0 < Algebra.trace ℚ E (h w w))
    (Λ : Submodule (𝓞 E) V) [Submodule.IsLattice E Λ] (δ : V ≃ₗ[E] V) (hδ : δ ∈ Formalism.HermitianLatticesTheory.isom h)
    (hδΛ : ∀ v, δ v ∈ Λ ↔ v ∈ Λ) (hW : W.map (δ : V →ₗ[E] V) = W) (hX : X.map (δ : V →ₗ[E] V) = X)
    {g₁ g₂ : ℕ} (hg₁ : g₁.Prime) (hg₂ : g₂.Prime) (hne : g₁ ≠ g₂)
    (hstep : ∀ w ∈ W, w ∈ Λ → ∃ a ∈ W, a ∈ Λ ∧ δ w - w - ((g₁ * g₂ : ℕ) : 𝓞 E) • a ∈ X) :
    ∀ w ∈ W, δ w - w ∈ X := by
  set Q := qEquiv δ W X hW hX with hQ
  have hlat := qLat_isLattice Λ W X
  have hiso : Q ∈ Formalism.HermitianLatticesTheory.isom (qForm h W X hR hL) := by
    have : ∀ a b, qForm h W X hR hL (Q a) (Q b) = qForm h W X hR hL a b := by
      intro a b
      induction a using Submodule.Quotient.induction_on with | H a => ?_
      induction b using Submodule.Quotient.induction_on with | H b => ?_
      rw [hQ, qEquiv_mk, qEquiv_mk, qForm_mk, qForm_mk]
      exact hδ a b
    exact this
  have hpq : ∀ q : QW W X, q ≠ 0 → 0 < Algebra.trace ℚ E (qForm h W X hR hL q q) := by
    intro q hq
    induction q using Submodule.Quotient.induction_on with | H w => ?_
    rw [qForm_mk]
    refine hpos w w.2 ?_
    intro hwX
    apply hq
    rw [Submodule.Quotient.mk_eq_zero]
    exact hwX
  have haut : Q ∈ Formalism.L2.Col.autLat (qLat Λ W X) := by
    have : Formalism.HermitianLatticesTheory.gmap Q (qLat Λ W X) = qLat Λ W X := by
      ext n
      constructor
      · rintro ⟨m, hm, rfl⟩
        obtain ⟨w, hwΛ, rfl⟩ := mem_qLat.1 hm
        refine mem_qLat.2 ⟨⟨δ w, (mem_of_map_eq hW _).2 w.2⟩, (hδΛ w).2 hwΛ, ?_⟩
        rfl
      · intro hn
        obtain ⟨w, hwΛ, rfl⟩ := mem_qLat.1 hn
        have h1 : δ (δ.symm w) ∈ W := by simpa using w.2
        have h2 : δ (δ.symm w) ∈ Λ := by simpa using hwΛ
        refine ⟨Submodule.Quotient.mk ⟨δ.symm w, (mem_of_map_eq hW _).1 h1⟩,
          mem_qLat.2 ⟨_, (hδΛ _).1 h2, rfl⟩, ?_⟩
        show Q _ = _
        rw [hQ, qEquiv_mk]
        congr 1
        apply Subtype.ext
        simp
    exact this
  have hunip : ∀ PP : Ideal (𝓞 E), ((g₁ * g₂ : ℕ) : 𝓞 E) ∈ PP →
      Formalism.L2.Col.UnipMod PP (qLat Λ W X) Q := by
    intro PP hPP
    refine ⟨haut, 1, fun q hq => ?_⟩
    obtain ⟨w, hwΛ, rfl⟩ := mem_qLat.1 hq
    obtain ⟨a, haW, haΛ, hXa⟩ := hstep w w.2 hwΛ
    have key : Q (Submodule.Quotient.mk w) - Submodule.Quotient.mk w =
        ((g₁ * g₂ : ℕ) : 𝓞 E) • (Submodule.Quotient.mk ⟨a, haW⟩ : QW W X) := by
      rw [hQ, qEquiv_mk, ← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
      simpa using hXa
    rw [pow_one, LinearMap.sub_apply, Module.End.one_apply, LinearEquiv.coe_coe, key]
    exact Submodule.smul_mem_smul hPP (mem_qLat.2 ⟨⟨a, haW⟩, haΛ, rfl⟩)
  obtain ⟨P₁, hP₁, hg₁P⟩ := Formalism.L2.SG.LemmaN.exists_prime_over E hg₁
  obtain ⟨P₂, hP₂, hg₂P⟩ := Formalism.L2.SG.LemmaN.exists_prime_over E hg₂
  have hfin : IsOfFinOrder Q :=
    Formalism.L2.Col.isOfFinOrder_of_isom (qForm h W X hR hL) (qForm_isSymm h hs W X hR hL) hpq hlat hiso haut
  have hmul : ((g₁ * g₂ : ℕ) : 𝓞 E) = (g₁ : 𝓞 E) * (g₂ : 𝓞 E) := by push_cast; ring
  have hone : Q = 1 := Formalism.L2.SG.LemmaN.lemmaNcGlob_of_exists E (QW W X) (qLat Λ W X) hlat Q hfin hg₁ hg₂
    hne hP₁.ne_top hP₂.ne_top hg₁P hg₂P (hunip P₁ (by rw [hmul]; exact Ideal.mul_mem_right _ _ hg₁P))
    (hunip P₂ (by rw [hmul]; exact Ideal.mul_mem_left _ _ hg₂P))
  intro w hw
  have h1 := congrArg (fun f : QW W X ≃ₗ[E] QW W X => f (Submodule.Quotient.mk ⟨w, hw⟩)) hone
  simp only [hQ, qEquiv_mk, LinearEquiv.coe_one, id_eq] at h1
  rw [Submodule.Quotient.eq] at h1
  simpa using h1
end Formalism.L2.SG.Pf

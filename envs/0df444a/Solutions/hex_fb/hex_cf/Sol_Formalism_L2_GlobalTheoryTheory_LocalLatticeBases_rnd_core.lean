-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rnd_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:55:41.479322+00:00
-- url     : https://prove2.me/submissions/1aa195ce-3593-4406-8eb7-00f244125522

import Definitions.hex_95.hex_61.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfFrobeniusSimilitude
import Definitions.hex_ca.hex_23.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrameTranslate
import Theorems.hex_e0.hex_eb.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rnd_tr_tr
import Theorems.hex_11.hex_dc.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rnd_tr_congr
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_41.hex_20.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_adelic_value_translate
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {ι : Type} [Fintype ι]
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (S : StepLevel F E σ J T f bad) (emb : ι → E →+* ℂ)
    (hc : ∀ τ x, emb τ (σ x) = starRingEnd ℂ (emb τ x))
    {g G : UPts σ J (FiniteAdeleRing (𝓞 F) F) → Frames (gramC J emb) → ℂ} (hg : g ∈ AdFun S emb) (hG : G ∈ AdFun S emb)
    (xc xu η η' : UPts σ J (FiniteAdeleRing (𝓞 F) F)) (γ γ' : GL (Fin n) E)
    (hγ : γ ∈ UJ (σ : E →+* E) J) (hγ' : γ' ∈ UJ (σ : E →+* E) J) (κ κ' k : S.U)
    (hU : bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ * xu.1 = xc.1 * η.1 * κ.1)
    (hD : bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ' * xc.1 = xu.1 * η'.1 * κ'.1)
    (hk : k.1 = η.1 * κ.1 * η'.1 * κ'.1) (hχ : S.chi k = S.chi κ * S.chi κ')
    (hfill : G xu = g (xu * η')) :
    G (xc * η) = g xc := by
  funext y
  have e1 : (xc * η).1 = bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ * xu.1 * (κ⁻¹ : S.U).1 := by
    simp only [Subgroup.coe_mul, hU, InvMemClass.coe_inv]; group
  have e2 : (xu * η').1 = bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ' * xc.1 * (κ'⁻¹ : S.U).1 := by
    simp only [Subgroup.coe_mul, hD, InvMemClass.coe_inv]; group
  have e0 : bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ' * xc.1 =
      xc.1 * k.1 := by
    rw [mul_assoc, hD, ← mul_assoc, ← mul_assoc, hU, hk]; group
  have e3 : xc.1 = bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (γ * γ') * xc.1 * (k⁻¹ : S.U).1 := by
    rw [map_mul, e0, InvMemClass.coe_inv]; group
  have hγγ : γ * γ' ∈ UJ (σ : E →+* E) J := (UJ (σ : E →+* E) J).mul_mem hγ hγ'
  have a1 := adelic_value_translate S emb hc hG γ hγ xu (xc * η) κ⁻¹ e1 y
  have a2 := adelic_value_translate S emb hc hg γ' hγ' xc (xu * η') κ'⁻¹ e2
    (frameTranslate emb hc γ⁻¹ ((UJ (σ : E →+* E) J).inv_mem hγ) y)
  have a3 := adelic_value_translate S emb hc hg (γ * γ') hγγ xc xc k⁻¹ e3 y
  rw [a1, hfill, a2, rnd_tr_tr,
    rnd_tr_congr emb hc (mul_inv_rev γ γ').symm _ ((UJ (σ : E →+* E) J).inv_mem hγγ)]
  rw [a3, map_inv, map_inv, map_inv, hχ]
  simp only [mul_inv, Units.val_mul, Units.val_inv_eq_inv_val]
  ring
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases

-- Prove2me | solution 1 for GlobalTheory.SUExt.extends_to_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:16:54.965818+00:00
-- url     : https://prove2.me/submissions/782da300-2183-4f37-9540-90034526983d

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_b8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocalStatement
import Definitions.hex_41.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtendSpecialUnitaryRep
import Theorems.hex_60.hex_9e.Thm_GlobalTheory_SUExt_one_mem_SUset
import Theorems.hex_44.hex_83.Thm_GlobalTheory_SUExt_mul_mem_SUset
import Theorems.hex_dc.hex_ee.Thm_GlobalTheory_SUExt_ne_zero_of_norm_one
import Theorems.hex_43.hex_c8.Thm_GlobalTheory_SUExt_extRep_eq
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_a6.hex_55.Thm_GlobalTheory_T_unitary_to_special_unitary_local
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SUExt
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.SUExt
theorem _root_.solution : ∀ (n : ℕ), 1 ≤ n → ∀ (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (m : ℤ) (π' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)),
    IsURepOn (SUset ε) π' →
    (∀ z : ℂ, z ^ n = 1 → ∀ v, π' (z • (1 : Matrix (Fin n) (Fin n) ℂ)) v = z ^ m • v) →
    ∃ π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H), Ext ε m π' π ∧ IsURepOn (UJset ε) π := by
  intro n hn ε H _ _ m π' hrep hc
  have hS := GlobalTheory.T.unitary_to_special_unitary_local n hn ε
  have hE : Ext ε m π' (extRep ε m π') := by
    intro z hz g hg
    have hg' : z⁻¹ • (z • g) ∈ SUset ε := by
      rwa [smul_smul, inv_mul_cancel₀ (ne_zero_of_norm_one hz), one_smul]
    rw [extRep_eq hn m π' hrep hc hz hg', smul_smul, inv_mul_cancel₀ (ne_zero_of_norm_one hz), one_smul]
  refine ⟨extRep ε m π', hE, ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · have h1 := hE 1 (by simp) 1 (one_mem_SUset ε)
    rw [one_smul] at h1
    rw [h1, _root_.one_zpow, one_smul, hrep.1.1]
  · intro a ha b hb
    obtain ⟨z, hz, a₀, ha₀, rfl, -⟩ := hS.1 a ha
    obtain ⟨w, hw, b₀, hb₀, rfl, -⟩ := hS.1 b hb
    have hab : z • a₀ * w • b₀ = (z * w) • (a₀ * b₀) := smul_mul_smul_comm z a₀ w b₀
    rw [hab, hE _ (by rw [norm_mul, hz, hw, one_mul]) _ (mul_mem_SUset ha₀ hb₀), hE z hz a₀ ha₀,
      hE w hw b₀ hb₀, hrep.1.2 a₀ ha₀ b₀ hb₀]
    ext v
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_smul,
      mul_zpow]
    rw [mul_comm (w ^ m)]
  · intro g hg v
    obtain ⟨z, hz, g₀, hg₀, rfl, -⟩ := hS.1 g hg
    rw [hE z hz g₀ hg₀, ContinuousLinearMap.smul_apply, norm_smul, norm_zpow, hz, _root_.one_zpow, one_mul,
      hrep.2.1 g₀ hg₀ v]
  · intro v g hg
    obtain ⟨U, ζ, hUo, hgU, hζc, hζ⟩ := hS.2.2 g hg
    have hζc' : ContinuousOn ζ (UJset ε ∩ U) := hζc.mono Set.inter_subset_right
    have hne : ∀ x ∈ UJset ε ∩ U, ζ x ≠ 0 := fun x hx => ne_zero_of_norm_one (hζ x hx.2 hx.1).1
    have h1 : ContinuousOn (fun x => ζ x ^ m) (UJset ε ∩ U) :=
      hζc'.zpow₀ m (fun x hx => Or.inl (hne x hx))
    have h2 : ContinuousOn (fun x => (ζ x)⁻¹ • x) (UJset ε ∩ U) :=
      (hζc'.inv₀ hne).smul continuousOn_id
    have h3 : ContinuousOn (fun x => π' ((ζ x)⁻¹ • x) v) (UJset ε ∩ U) :=
      (hrep.2.2 v).comp h2 (fun x hx => (hζ x hx.2 hx.1).2)
    have hs : ContinuousOn (fun x => ζ x ^ m • π' ((ζ x)⁻¹ • x) v) (UJset ε ∩ U) := h1.smul h3
    have heq : Set.EqOn (fun x => extRep ε m π' x v) (fun x => ζ x ^ m • π' ((ζ x)⁻¹ • x) v)
        (UJset ε ∩ U) := by
      intro x hx
      simp only
      rw [extRep_eq hn m π' hrep hc (hζ x hx.2 hx.1).1 (hζ x hx.2 hx.1).2,
        ContinuousLinearMap.smul_apply]
    exact (continuousWithinAt_inter (hUo.mem_nhds hgU)).1 ((hs.congr heq) g ⟨hg, hgU⟩)
end GlobalTheory.SUExt

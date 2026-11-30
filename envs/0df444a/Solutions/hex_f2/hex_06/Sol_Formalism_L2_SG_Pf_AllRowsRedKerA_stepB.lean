-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsRedKerA.stepB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:56:16.919058+00:00
-- url     : https://prove2.me/submissions/59ea57a7-24c7-4873-a14c-978f280f9644

import Mathlib
import Definitions.hex_1c.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RedBasicsPf
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_af.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKerA
import Theorems.hex_61.hex_62.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_iE_int
import Theorems.hex_82.hex_4c.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_hhat_sub_right
import Theorems.hex_ba.hex_fc.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_hhat_sub_left
import Theorems.hex_05.hex_8a.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_hhat_fmat
import Theorems.hex_0b.hex_c9.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_hhat_Lq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_47.hex_5b.Thm_Formalism_L2_SG_Pf_RedBasicsPf_exists_ideal_element_not_mem
import Theorems.hex_c5.hex_db.Thm_Formalism_L2_SG_Pf_RedBasicsPf_smul_mem
import Theorems.hex_28.hex_8d.Thm_Formalism_L2_SG_Pf_RedBasicsPf_stab_w
import Theorems.hex_e3.hex_49.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_inv
import Theorems.hex_5b.hex_d2.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_sub_mv
import Theorems.hex_0a.hex_8a.Thm_Formalism_L2_SG_Pf_unitaryCongruence_fmat_inv_mul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3a.hex_38.Thm_PIW_AdelClassFin_DictGen_fmat_inv_mul
import Theorems.hex_6c.hex_10.Thm_PIW_AdelClassFin_DictGen_fmat_mul_inv
import Theorems.hex_66.hex_14.Thm_PIW_AdelClassFin_dual_hat_lattice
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
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsRedKerA
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
variable (I : AutInst)
namespace Formalism.L2.SG.Pf.AllRowsRedKerA
theorem _root_.solution {w : HeightOneSpectrum (𝓞 I.E)} {x : I.Gf} (hx : x ∈ I.Kset)
    (hA : ∀ y ∈ I.Lf, (I.fmat x - 1) *ᵥ y ∈ Lq I w) : ∀ y ∈ I.Lf, (I.fmat x - 1) *ᵥ y ∈ Lq I (wc I w) := by
  obtain ⟨t, β, htw, ht0, hβ, hβw⟩ := exists_ideal_element_not_mem I (wc I w)
  intro y hy
  set z := (I.fmat x - 1) *ᵥ y with hz_def
  have hz : z ∈ I.Lf := K_sub_mv I hx hy
  have hxi : x⁻¹ ∈ I.Kset := K_inv I hx

  have hsw : ∀ u ∈ I.Lf, hhat I u z = hhat I ((I.fmat x⁻¹ - 1) *ᵥ u) y := by
    intro u _
    have e1 : hhat I u (I.fmat x *ᵥ y) = hhat I (I.fmat x⁻¹ *ᵥ u) y := by
      conv_lhs => rw [show u = I.fmat x *ᵥ (I.fmat x⁻¹ *ᵥ u) by
        rw [Matrix.mulVec_mulVec, DictGen.fmat_mul_inv, Matrix.one_mulVec]]
      exact hhat_fmat I x _ _
    rw [hz_def, Matrix.sub_mulVec, Matrix.one_mulVec, hhat_sub_right, e1, Matrix.sub_mulVec, Matrix.one_mulVec,
      hhat_sub_left]
  have hmem : ∀ u ∈ I.Lf, (I.fmat x⁻¹ - 1) *ᵥ u ∈ Lq I w := by
    intro u hu
    have e : (I.fmat x⁻¹ - 1) *ᵥ u = -(I.fmat x⁻¹ *ᵥ ((I.fmat x - 1) *ᵥ u)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_sub, DictGen.fmat_inv_mul, Matrix.mul_one, Matrix.sub_mulVec,
        Matrix.sub_mulVec, Matrix.one_mulVec]
      abel
    rw [e]
    exact neg_mem (stab_w I w hxi (hA u hu))
  have hint : ∀ u ∈ I.Lf, ∃ s ∈ IntAf I.F I.E, iE I β * hhat I u z = iE I t * s := by
    intro u hu
    rw [hsw u hu]
    exact hhat_Lq I hβ (hmem u hu) hy
  have htE : ((t : 𝓞 I.E) : I.E) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 ht0
  set c : I.E ⊗[I.F] Af I.F := Formalism.UG.inclE (F := I.F) (Af I.F) (((t : 𝓞 I.E) : I.E)⁻¹)
  have hct : c * iE I t = 1 := by
    simp only [c, iE, ← map_mul, inv_mul_cancel₀ htE, map_one]
  have hz' : c • (iE I β • z) ∈ I.Lf := by
    refine dual_hat_lattice I _ fun u hu => ?_
    obtain ⟨s, hs, e⟩ := hint u hu
    rw [DictLat.hhat_smul_right, DictLat.hhat_smul_right, e, ← mul_assoc, hct, one_mul]
    exact hs
  have hβz : iE I β • z ∈ Lq I (wc I w) := by
    have e : iE I β • z = iE I t • (c • (iE I β • z)) := by
      rw [smul_smul, mul_comm, hct, one_smul]
    rw [e]
    exact smul_mem I (wc I w) htw hz'
  obtain ⟨γ, i, hi, hγ⟩ := Ideal.IsMaximal.exists_inv (inferInstance : (wc I w).asIdeal.IsMaximal) hβw
  have hγ' : iE I γ * iE I β + iE I i = 1 := by
    have := congrArg (fun a : 𝓞 I.E => Formalism.UG.inclE (F := I.F) (Af I.F) (a : I.E)) hγ
    simpa [iE, map_add, map_mul] using this
  have e2 : z = iE I γ • (iE I β • z) + iE I i • z := by
    rw [smul_smul, ← add_smul, hγ', one_smul]
  rw [e2]
  exact add_mem ((Lq I (wc I w)).smul_mem ⟨iE I γ, iE_int I γ⟩ hβz) (smul_mem I (wc I w) hi hz)
end Formalism.L2.SG.Pf.AllRowsRedKerA

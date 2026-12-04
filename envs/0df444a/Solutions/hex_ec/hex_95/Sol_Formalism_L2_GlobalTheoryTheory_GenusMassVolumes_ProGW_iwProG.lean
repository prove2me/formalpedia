-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW.iwProG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:07:31.182155+00:00
-- url     : https://prove2.me/submissions/517f6fca-6588-4547-ab1b-be20d0087239

import Mathlib
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_10.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_ProGTransfer
import Definitions.hex_64.hex_6c.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_OneAddPowOfSq
import Definitions.hex_ec.hex_b4.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_SmallOrderPrimeLogSumBound
import Definitions.hex_ea.hex_09.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_GramDetIsUnit
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_03.hex_29.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_LevelsProGOfSplitAlgebra
import Theorems.hex_61.hex_b9.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_ProGW_isProGrp_map
import Theorems.hex_5a.hex_5b.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_ProGW_tendsto_of_mem_pow
import Theorems.hex_36.hex_ea.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_ProGW_congPow
import Theorems.hex_d7.hex_2a.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_ProGW_units_tendsto_one
import Theorems.hex_30.hex_2b.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_ProGW_compactOv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c7.hex_eb.Thm_Formalism_L2_G_Triv_SmallOrderPrimeLogSumBound
import Theorems.hex_55.hex_b9.Thm_Formalism_L2_G_Triv_closure_upperUni
import Theorems.hex_bb.hex_a8.Thm_Formalism_L2_G_Triv_natCast_mem_max
import Theorems.hex_17.hex_e1.Thm_Formalism_L2_G_Triv_unip_pow
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
import Theorems.hex_e2.hex_e4.Thm_UpperTheory_Reformulated_B_Qe27_closure_upperUni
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
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Topology Filter
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW
open Formalism.UG.P
variable {F : Type} [Field F] [NumberField F]
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW
theorem _root_.solution : Formalism.L2.G.Triv.IwProG := by
  intro F _ _ k v g hg hgv
  haveI := compactOv v
  set O := v.adicCompletionIntegers F
  set 𝔪 := IsLocalRing.maximalIdeal O with h𝔪
  have hmax : (g : O) ∈ 𝔪 := Formalism.L2.G.Triv.natCast_mem_max v g hgv
  have hI : (⨅ n : ℕ, 𝔪 ^ n) = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing 𝔪 (Ideal.IsMaximal.ne_top inferInstance)
  let S : Subgroup (GL (Fin k) O) := (Subgroup.closure (upperUni k (O ⧸ 𝔪))).comap (redGL 𝔪)
  have hred : ∀ (a : GL (Fin k) O) (i j : Fin k),
      ((redGL 𝔪 a : GL (Fin k) (O ⧸ 𝔪)) : Matrix (Fin k) (Fin k) (O ⧸ 𝔪)) i j =
        Ideal.Quotient.mk 𝔪 ((a : Matrix (Fin k) (Fin k) O) i j) := fun a i j => rfl
  have hmem : ∀ a : GL (Fin k) O, a ∈ S ↔ ∀ i j : Fin k,
      (j < i → (a : Matrix (Fin k) (Fin k) O) i j ∈ 𝔪) ∧ (a : Matrix (Fin k) (Fin k) O) i i - 1 ∈ 𝔪 := by
    intro a
    constructor
    · intro ha i j
      have h := Formalism.L2.G.Triv.closure_upperUni _ _ (Subgroup.mem_comap.1 ha) i j
      rw [hred, hred] at h
      refine ⟨fun hji => Ideal.Quotient.eq_zero_iff_mem.1 (h.1 hji), ?_⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, h.2, sub_self]
    · intro h
      apply Subgroup.mem_comap.2
      apply Subgroup.subset_closure
      intro i j
      rw [hred, hred]
      refine ⟨fun hji => Ideal.Quotient.eq_zero_iff_mem.2 ((h i j).1 hji), ?_⟩
      have := Ideal.Quotient.eq_zero_iff_mem.2 (h i j).2
      rwa [map_sub, map_one, sub_eq_zero] at this
  have hent : ∀ i j : Fin k, Continuous (fun a : GL (Fin k) O => (a : Matrix (Fin k) (Fin k) O) i j) :=
    fun i j => Units.continuous_val.matrix_elem i j
  have hmcl : IsClosed (𝔪 : Set O) := (Ideal.isCompact_of_fg (IsNoetherian.noetherian _)).isClosed
  have hScl : IsClosed (S : Set (GL (Fin k) O)) := by
    have : (S : Set (GL (Fin k) O)) = ⋂ i : Fin k, ⋂ j : Fin k,
        ({a : GL (Fin k) O | j < i → (a : Matrix (Fin k) (Fin k) O) i j ∈ 𝔪} ∩
          {a : GL (Fin k) O | (a : Matrix (Fin k) (Fin k) O) i i - 1 ∈ 𝔪}) := by
      ext a
      simp only [SetLike.mem_coe, hmem, Set.mem_iInter, Set.mem_inter_iff, Set.mem_setOf_eq]
    rw [this]
    refine isClosed_iInter fun i => isClosed_iInter fun j => IsClosed.inter ?_ ?_
    · by_cases hji : j < i
      · simp only [hji, true_implies]; exact hmcl.preimage (hent i j)
      · simp only [hji, false_implies, Set.setOf_true]; exact isClosed_univ
    · exact hmcl.preimage ((hent i i).sub continuous_const)
  have : CompactSpace (Matrix (Fin k) (Fin k) O) := inferInstanceAs (CompactSpace (Fin k → Fin k → O))
  have hcS : IsCompact (S : Set (GL (Fin k) O)) := hScl.isCompact
  have hpow : ∀ a ∈ S, Tendsto (fun m : ℕ => a ^ (g ^ m)) atTop (𝓝 1) := by
    intro a ha
    obtain ⟨s, hs⟩ : ∃ s, k ≤ g ^ s := ⟨k, (Nat.lt_pow_self hg.one_lt).le⟩
    have hA : ∀ i j : Fin k, j ≤ i → ((a : Matrix (Fin k) (Fin k) O) - 1) i j ∈ 𝔪 := by
      intro i j hji
      rcases hji.lt_or_eq with h | h
      · rw [Matrix.sub_apply, Matrix.one_apply_ne h.ne', sub_zero]
        exact ((hmem a).1 ha i j).1 h
      · subst h
        rw [Matrix.sub_apply, Matrix.one_apply_eq]
        exact ((hmem a).1 ha j j).2
    set B := a ^ (g ^ s) with hB
    have hBv : (B : Matrix (Fin k) (Fin k) O) = (a : Matrix (Fin k) (Fin k) O) ^ (g ^ s) := by
      rw [hB, Units.val_pow_eq_pow_val]
    have hB1 : ∀ i j, ((B : Matrix (Fin k) (Fin k) O) - 1) i j ∈ 𝔪 := by
      intro i j; rw [hBv]; exact Formalism.L2.G.Triv.unip_pow 𝔪 g hg hmax _ hA s hs i j
    have hC : ∀ m (i j : Fin k), (((B ^ (g ^ m) : GL (Fin k) O) : Matrix (Fin k) (Fin k) O) - 1) i j ∈ 𝔪 ^ (m + 1) := by
      intro m i j
      rw [Units.val_pow_eq_pow_val]
      exact congPow 𝔪 g k hmax _ hB1 m i j
    have e : ∀ m, a ^ (g ^ (m + s)) = B ^ (g ^ m) := fun m => by rw [hB, ← pow_mul, ← pow_add, add_comm]
    rw [← Filter.tendsto_add_atTop_iff_nat s]
    simp only [e]
    refine units_tendsto_one _ ?_ ?_
    · refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
      refine tendsto_of_mem_pow 𝔪 hI _ _ fun m => ?_
      have := hC m i j
      rwa [Matrix.sub_apply] at this
    · refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
      refine tendsto_of_mem_pow 𝔪 hI _ _ fun m => ?_
      set u := B ^ (g ^ m)
      have hid : ((u⁻¹ : GL (Fin k) O) : Matrix (Fin k) (Fin k) O) - 1 =
          -(((u⁻¹ : GL (Fin k) O) : Matrix (Fin k) (Fin k) O) * ((u : Matrix (Fin k) (Fin k) O) - 1)) := by
        rw [mul_sub, Units.inv_mul, mul_one, neg_sub]
      have : (((u⁻¹ : GL (Fin k) O) : Matrix (Fin k) (Fin k) O) - 1) i j ∈ 𝔪 ^ (m + 1) := by
        rw [hid, Matrix.neg_apply, Ideal.neg_mem_iff, Matrix.mul_apply]
        exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hC m l j)
      rwa [Matrix.sub_apply] at this
  have hφ : Continuous (algebraMap O (v.adicCompletion F)) := continuous_subtype_val
  have hcont : Continuous (bc (n := Fin k) (algebraMap O (v.adicCompletion F))) :=
    Continuous.units_map _ (continuous_id.matrix_map hφ)
  exact isProGrp_map g hg _ hcont S hcS hpow
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW

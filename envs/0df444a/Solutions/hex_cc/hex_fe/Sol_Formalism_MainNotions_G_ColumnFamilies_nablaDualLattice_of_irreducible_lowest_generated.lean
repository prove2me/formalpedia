-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.nablaDualLattice_of_irreducible_lowest_generated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:07:31.283889+00:00
-- url     : https://prove2.me/submissions/52ea0c2d-8192-43f6-9a27-1d8f49aa99a0

import Definitions.hex_de.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DualWeightVectorApplyEqZeroOfNeNeg
import Definitions.hex_ed.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DeltaIntegralEnvelopingStable
import Definitions.hex_7f.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_NablaDualLatticeOfIrreducibleLowestGenerated
import Theorems.hex_47.hex_b0.Thm_Formalism_MainNotions_G_ColumnFamilies_NSub_stable
import Theorems.hex_f0.hex_4b.Thm_Formalism_MainNotions_G_ColumnFamilies_dualWeight_eq_neg_lowestWeight
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_9e.hex_cf.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_add
import Theorems.hex_e8.hex_98.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_mul
import Theorems.hex_1f.hex_9b.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_zero
import Theorems.hex_fe.hex_50.Thm_Formalism_MainNotions_G_ColumnFamilies_dualLattice_comp_integralMonoid_mem
import Theorems.hex_94.hex_15.Thm_Formalism_MainNotions_G_ColumnFamilies_dual_weightVector_apply_eq_zero_of_ne_neg
import Theorems.hex_62.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_integral_dual_preserved_by_integralMonoid
import Theorems.hex_75.hex_b8.Thm_Formalism_MainNotions_G_GLWeightTheory_delta_integral_enveloping_stable
import Theorems.hex_2b.hex_f2.Thm_Formalism_MainNotions_G_GLWeightTheory_sum_other_weights_mem
import Theorems.hex_84.hex_2a.Thm_Formalism_MainNotions_G_GLWeightTheory_weight_component_decomposition
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (hIrr : ContragredientIrreducibleGeneratedByHighestWeight) (hLow : DualFunctionalInjectiveOnLowestWeightSpace) (hGen : DeltaGeneratedByLowestWeightVector) : NablaContragredientEqDualLatticeDelta := by
  intro p _ O _ _ _ _ S n V _ _ _ _ E mu v v' hI hv' hnorm
  have hcz : CharZero (KK O) := charZero_of_injective_algebraMap (IsFractionRing.injective O (KK O))
  obtain ⟨x0, hx0D, hx0w, hx01, hDel⟩ := hGen p O S n V E mu v v' hI hv' hnorm
  have hI' := hIrr p O S n V E mu v v' hI hv'
  obtain ⟨hlow1, hlow2⟩ := hLow p O S n V E mu v v' hI hv'
  have hE : (⨆ nu : Fin n → ℤ, weightSp E nu) = ⊤ := hI.1.2.2
  have hE' : (⨆ nu : Fin n → ℤ, weightSp (dualOps E) nu) = ⊤ := hI'.1.2.2

  have hN1a : ∀ ψ ∈ otherWts (dualOps E) (dualWt mu), ψ x0 = 0 := by
    intro ψ hψ
    have hle : otherWts (dualOps E) (dualWt mu) ≤
        LinearMap.ker (LinearMap.applyₗ x0 : Module.Dual (KK O) V →ₗ[KK O] KK O) := by
      refine iSup₂_le fun nu hnu => ?_
      intro φ hφ
      exact dual_weightVector_apply_eq_zero_of_ne_neg E hφ hx0w (fun h => hnu (h.trans (dualWeight_eq_neg_lowestWeight mu).symm))
    exact hle hψ
  have hN1b : ∀ ψ : Module.Dual (KK O) V, ψ x0 = 0 → ψ ∈ otherWts (dualOps E) (dualWt mu) := by
    intro ψ hψ
    obtain ⟨y0, F, f, hF, hy0, hf, hs⟩ := weight_component_decomposition (O := O) (dualOps E) hE' (dualWt mu) ψ
    have hrest := sum_other_weights_mem (O := O) (dualOps E) (dualWt mu) F hF f hf
    have hy00 : y0 x0 = 0 := by
      have h1 := congrArg (fun φ : Module.Dual (KK O) V => φ x0) hs
      simp only [LinearMap.add_apply] at h1
      rw [hψ, hN1a _ hrest, add_zero] at h1
      exact h1.symm
    have hy0z : y0 = 0 := by
      ext x
      have hx : x ∈ ⨆ nu : Fin n → ℤ, weightSp E nu := hE ▸ Submodule.mem_top
      induction hx using Submodule.iSup_induction' with
      | mem nu x hx =>
        by_cases hnu : nu = lowWt mu
        · subst hnu
          have h2 : x - (v' x) • x0 = 0 := by
            apply hlow1 _ (Submodule.sub_mem _ hx (Submodule.smul_mem _ _ hx0w))
            rw [map_sub, map_smul, hx01, smul_eq_mul, mul_one, sub_self]
          rw [sub_eq_zero.1 h2, map_smul, hy00, smul_zero, LinearMap.zero_apply]
        · rw [LinearMap.zero_apply]
          refine dual_weightVector_apply_eq_zero_of_ne_neg E hy0 hx (fun h => hnu ?_)
          have : -lowWt mu = -nu := (dualWeight_eq_neg_lowestWeight mu).symm.trans h
          exact (neg_injective this).symm
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, ha, hb]; simp
    rw [hs, hy0z, zero_add]
    exact hrest
  have hNab : Nabla (O := O) (dualOps E) (dualWt mu) v' = (NSub (O := O) E x0 : Set _) := by
    ext φ
    constructor
    · intro hφ u' hu
      obtain ⟨c, hc⟩ := hφ u' hu
      have := hN1a _ hc
      rw [LinearMap.sub_apply, LinearMap.smul_apply, hx01, smul_eq_mul, mul_one, sub_eq_zero] at this
      exact ⟨c, this.symm⟩
    · intro hφ u' hu
      obtain ⟨c, hc⟩ := hφ u' hu
      refine ⟨c, hN1b _ ?_⟩
      rw [LinearMap.sub_apply, LinearMap.smul_apply, hx01, smul_eq_mul, mul_one, hc, sub_self]
  rw [hNab]
  ext φ
  constructor
  · intro hφ x hx
    rw [hDel] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u, hu, rfl⟩ := hy
      have h1 := dualLattice_comp_integralMonoid_mem E hE' (NSub (O := O) E x0) (NSub_stable E x0) hu φ hφ
      have h2 := h1 1 (Submonoid.one_mem _)
      exact h2
    | zero => rw [map_zero]; exact Oval.zero
    | add a b _ _ ha hb => rw [map_add]; exact Oval.add ha hb
    | smul c a _ ha =>
      rw [← algebraMap_smul (KK O) c a, map_smul, smul_eq_mul]
      exact Oval.mul ⟨c, rfl⟩ ha
  · intro hφ u' hu
    exact integral_dual_preserved_by_integralMonoid E hE (Delta (O := O) E v) (delta_integral_enveloping_stable E v) hu φ hφ x0 hx0D
end Formalism.MainNotions.G.ColumnFamilies

-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LocalGlobalPassage.l3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:54:09.023375+00:00
-- url     : https://prove2.me/submissions/80f628bc-0413-4212-ab0b-4a29fcbc9c29

import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_2d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndexDeterminant_NegLogValuation
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
import Theorems.hex_da.hex_2d.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_exists_loc_basis
import Theorems.hex_16.hex_0b.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_localization_up_congr
import Theorems.hex_0a.hex_cc.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_up_span_range
import Theorems.hex_81.hex_a4.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_iota_eq_sum
import Theorems.hex_2a.hex_02.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_span_iota_basis
import Theorems.hex_29.hex_c8.Thm_Formalism_DivisionValues_StepBAux_lidx_congr
import Theorems.hex_06.hex_d8.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_isDVR_OO
import Theorems.hex_e2.hex_a8.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_mem_localization_iff_mem_span
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_31.hex_70.Thm_PI_LatIdxDetW_lidx_congr
import Theorems.hex_01.hex_6d.Thm_PI_LatIdxDetW_lidx_free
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
import Theorems.hex_bc.hex_85.Thm_UpperTheory_Reformulated_B_Qi33_exists_loc_basis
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
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LocalGlobalPassage
open Formalism.HermitianLatticesTheory (lidx localization₂ locLen locS)
open Formalism.EigenvalueLevelCeiling.ThreeFormsAlt (OO isDVR_OO mem_localization_iff_mem_span)
open Formalism.HermitianLatticesTheory
variable {K0 K : Type} [Field K0] [NumberField K0] [Field K] [NumberField K] [Algebra K0 K]
  {Z0 : Type} [AddCommGroup Z0] [Module K0 Z0] [FiniteDimensional K0 Z0] [Module (𝓞 K0) Z0] [IsScalarTower (𝓞 K0) K0 Z0]
  {n : ℕ}
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
theorem _root_.solution (h3a : ValuationMulRamificationIndex K0 K) (ι : Z0 →ₗ[K0] (Fin n → K)) : IndexMulRamificationIndex ι := by
  intro hind htop A0 C0 hAfg hA hCfg hC v
  let _ : StarRing K0 := starRingOfComm
  obtain ⟨a, ha⟩ := exists_loc_basis (v.under (𝓞 K0)) A0 hAfg hA
  obtain ⟨c, hc⟩ := exists_loc_basis (v.under (𝓞 K0)) C0 hCfg hC
  let aK : Basis (Fin (finrank K0 Z0)) K (Fin n → K) :=
    Basis.mk (hind _ a a.linearIndependent) (span_iota_basis ι htop a)
  let cK : Basis (Fin (finrank K0 Z0)) K (Fin n → K) :=
    Basis.mk (hind _ c c.linearIndependent) (span_iota_basis ι htop c)
  have haK : ∀ i, aK i = ι (a i) := fun i => Basis.mk_apply _ _ i
  have hcK : ∀ i, cK i = ι (c i) := fun i => Basis.mk_apply _ _ i
  let γ0 : Z0 ≃ₗ[K0] Z0 := a.equiv c (Equiv.refl _)
  let γ : (Fin n → K) ≃ₗ[K] (Fin n → K) := aK.equiv cK (Equiv.refl _)
  have hγ0 : ∀ i, γ0 (a i) = c i := fun i => by simp [γ0]
  have hγ : ∀ i, γ (aK i) = cK i := fun i => by simp [γ]
  have hL : lidx (v.under (𝓞 K0)).asIdeal A0 C0 =
      FractionalIdeal.count K0 (v.under (𝓞 K0))
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K0)) (LinearMap.det (γ0 : Z0 →ₗ[K0] Z0))) := by
    rw [PI.LatIdxDetW.lidx_congr _ ha hc, ← PI.LatIdxDetW.lidx_free (v.under (𝓞 K0)) a γ0]
    congr 1
    rw [Submodule.map_span, ← Set.range_comp]
    refine congrArg (Submodule.span (𝓞 K0)) (congrArg Set.range ?_)
    funext i
    exact (hγ0 i).symm
  have hR : lidx v.asIdeal (up ι A0) (up ι C0) =
      FractionalIdeal.count K v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (LinearMap.det (γ : (Fin n → K) →ₗ[K] (Fin n → K)))) := by
    have h1 := localization_up_congr ι v ha
    have h2 := localization_up_congr ι v hc
    rw [up_span_range] at h1 h2
    have e1 : (Set.range fun i => ι (a i)) = Set.range aK := by
      congr 1; funext i; exact (haK i).symm
    have e2 : (Set.range fun i => ι (c i)) = Set.range cK := by
      congr 1; funext i; exact (hcK i).symm
    rw [e1] at h1
    rw [e2] at h2
    rw [PI.LatIdxDetW.lidx_congr _ h1 h2, ← PI.LatIdxDetW.lidx_free v aK γ]
    congr 1
    rw [Submodule.map_span, ← Set.range_comp]
    refine congrArg (Submodule.span (𝓞 K)) (congrArg Set.range ?_)
    funext i
    exact (hγ i).symm
  have hrepr : ∀ (z : Z0) (i : Fin (finrank K0 Z0)), aK.repr (ι z) i = algebraMap K0 K (a.repr z i) := by
    intro z i
    have h1 : ι z = ∑ i, algebraMap K0 K (a.repr z i) • aK i := by
      rw [iota_eq_sum ι a z]
      exact Finset.sum_congr rfl fun i _ => by rw [haK]
    rw [h1, Basis.repr_sum_self]
  have hdet : LinearMap.det (γ : (Fin n → K) →ₗ[K] (Fin n → K)) =
      algebraMap K0 K (LinearMap.det (γ0 : Z0 →ₗ[K0] Z0)) := by
    rw [← LinearMap.det_toMatrix aK, ← LinearMap.det_toMatrix a, RingHom.map_det]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply]
    show aK.repr (γ (aK j)) i = algebraMap K0 K (a.repr (γ0 (a j)) i)
    rw [hγ, hγ0, hcK, hrepr]
  rw [hL, hR, hdet]
  exact h3a v _ (LinearEquiv.isUnit_det' γ0).ne_zero
end Formalism.MainNotions.Gaps.LocalGlobalPassage

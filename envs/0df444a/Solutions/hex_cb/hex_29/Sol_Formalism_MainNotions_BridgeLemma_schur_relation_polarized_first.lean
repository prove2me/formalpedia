-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.schur_relation_polarized_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:02:02.41153+00:00
-- url     : https://prove2.me/submissions/368eb72c-f780-4cef-a016-4c3473de6399

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_65.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionConvolutionIdentity
import Theorems.hex_d9.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_sesquilinear_eq_zero_of_diag
import Theorems.hex_a8.hex_0c.Thm_Formalism_MainNotions_BridgeLemma_schur_product_integrable
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory
open scoped InnerProductSpace ComplexOrder ENNReal
variable {G : Type} [Group G] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (σ : G →* (H →L[ℂ] H)) (hc : ∀ x, Continuous fun g => σ g x) (d : ℝ)
    (hS : SchurOrthogonalityRelation μ σ d) (y x1 x2 : H) :
    ∫ g, ⟪y, σ g x1⟫_ℂ * (starRingEnd ℂ) ⟪y, σ g x2⟫_ℂ ∂μ - ⟪x2, x1⟫_ℂ * ⟪y, y⟫_ℂ / d = 0 := by
  have hI : ∀ u v : H, Integrable (fun g => ⟪y, σ g u⟫_ℂ * (starRingEnd ℂ) ⟪y, σ g v⟫_ℂ) μ :=
    fun u v => schur_product_integrable μ σ hc d hS u v y y
  refine sesquilinear_eq_zero_of_diag (fun a b => ∫ g, ⟪y, σ g a⟫_ℂ * (starRingEnd ℂ) ⟪y, σ g b⟫_ℂ ∂μ - ⟪b, a⟫_ℂ * ⟪y, y⟫_ℂ / d)
    ?_ ?_ ?_ ?_ ?_ x1 x2
  · intro a a' b
    have hpt : ∀ g, ⟪y, σ g (a + a')⟫_ℂ * (starRingEnd ℂ) ⟪y, σ g b⟫_ℂ =
        ⟪y, σ g a⟫_ℂ * (starRingEnd ℂ) ⟪y, σ g b⟫_ℂ + ⟪y, σ g a'⟫_ℂ * (starRingEnd ℂ) ⟪y, σ g b⟫_ℂ := by
      intro g
      rw [map_add, inner_add_right, add_mul]
    simp only [hpt]
    rw [integral_add (hI a b) (hI a' b), inner_add_right]
    ring
  · intro c a b
    have hpt : ∀ g, ⟪y, σ g (c • a)⟫_ℂ * (starRingEnd ℂ) ⟪y, σ g b⟫_ℂ =
        c * (⟪y, σ g a⟫_ℂ * (starRingEnd ℂ) ⟪y, σ g b⟫_ℂ) := by
      intro g
      rw [map_smul, inner_smul_right, mul_assoc]
    simp only [hpt]
    rw [integral_const_mul, inner_smul_right]
    ring
  · intro a b b'
    have hpt : ∀ g, ⟪y, σ g a⟫_ℂ * (starRingEnd ℂ) ⟪y, σ g (b + b')⟫_ℂ =
        ⟪y, σ g a⟫_ℂ * (starRingEnd ℂ) ⟪y, σ g b⟫_ℂ + ⟪y, σ g a⟫_ℂ * (starRingEnd ℂ) ⟪y, σ g b'⟫_ℂ := by
      intro g
      rw [map_add, inner_add_right, map_add, mul_add]
    simp only [hpt]
    rw [integral_add (hI a b) (hI a b'), inner_add_left]
    ring
  · intro c a b
    have hpt : ∀ g, ⟪y, σ g a⟫_ℂ * (starRingEnd ℂ) ⟪y, σ g (c • b)⟫_ℂ =
        (starRingEnd ℂ) c * (⟪y, σ g a⟫_ℂ * (starRingEnd ℂ) ⟪y, σ g b⟫_ℂ) := by
      intro g
      rw [map_smul, inner_smul_right, map_mul]
      ring
    simp only [hpt]
    rw [integral_const_mul, inner_smul_left]
    ring
  · intro a
    have hpt : ∀ g, ⟪y, σ g a⟫_ℂ * (starRingEnd ℂ) ⟪y, σ g a⟫_ℂ = ((‖⟪y, σ g a⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      intro g
      first
        | rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        | (rw [RCLike.mul_conj]; push_cast; rfl)
        | simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hn : ∀ v : H, ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      intro v
      first
        | exact_mod_cast inner_self_eq_norm_sq_to_K v
        | (rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl)
        | simp [inner_self_eq_norm_sq_to_K]
    simp only [hpt]
    rw [integral_complex_ofReal, (hS a y).2, hn a, hn y]
    push_cast
    ring
end Formalism.MainNotions.BridgeLemma

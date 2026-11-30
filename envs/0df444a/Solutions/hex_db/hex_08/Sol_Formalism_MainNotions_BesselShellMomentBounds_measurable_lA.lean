-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.measurable_lA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:37:59.99852+00:00
-- url     : https://prove2.me/submissions/5fad1f22-5230-43fa-955e-48f0bd775513

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_1b.hex_47.Thm_Formalism_MainNotions_BesselShellMomentBounds_continuous_eucl
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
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
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.S.Pv.Frames
variable {k r : ℕ}
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (a : Fin (r + 1)) :
    Measurable (fun x : Mt k r => lA k r z (Matrix.of x) a) := by
  apply measurable_of_Iio
  intro c
  set S := Submodule.span ℂ (Set.range fun b : {b : Fin r // b.val < a.val} => bvec (eI k r b.1)) with hS
  set U : Set (Mt k r) := {x | (Matrix.of x).det ≠ 0} with hU
  have hdetc : Continuous (fun x : Mt k r => (Matrix.of x).det) :=
    Continuous.matrix_det (continuous_id : Continuous fun x : Mt k r => (x : Matrix _ _ ℂ))
  have hUo : IsOpen U := isOpen_ne_fun hdetc continuous_const
  have hset : (fun x : Mt k r => lA k r z (Matrix.of x) a) ⁻¹' Set.Iio c =
      (⋃ y ∈ S, U ∩ (fun x : Mt k r => eucl ((Matrix.of x)⁻¹ *ᵥ (fvec k r z a - y))) ⁻¹' Set.Iio c) ∪
        (Uᶜ ∩ {x | 0 < c}) := by
    ext x
    have hlt : lA k r z (Matrix.of x) a < c ↔ ∃ y ∈ S, eucl ((Matrix.of x)⁻¹ *ᵥ (fvec k r z a - y)) < c := by
      unfold lA
      rw [csInf_lt_iff]
      · constructor
        · rintro ⟨t, ⟨y, hy, rfl⟩, ht⟩; exact ⟨y, hy, ht⟩
        · rintro ⟨y, hy, ht⟩; exact ⟨_, ⟨y, hy, rfl⟩, ht⟩
      · refine ⟨0, ?_⟩
        rintro t ⟨y, hy, rfl⟩
        exact Real.sqrt_nonneg _
      · exact ⟨_, 0, Submodule.zero_mem _, rfl⟩
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_ofPred_eq, exists_prop]
    rw [hlt]
    by_cases hx : x ∈ U
    · simp [hx]
    · have hx' : ¬ IsUnit (Matrix.of x).det := by
        intro h; exact hx h.ne_zero
      have hinv : (Matrix.of x)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ hx'
      simp only [hx, false_and, and_false, exists_false, not_false_eq_true, true_and, false_or, hinv, zero_mulVec]
      have h0 : eucl (0 : Fin (2 * r + k + 1) → ℂ) = 0 := by simp [eucl]
      rw [h0]
      constructor
      · rintro ⟨_, _, h⟩; exact h
      · intro h; exact ⟨0, Submodule.zero_mem _, h⟩
  rw [hset]
  refine MeasurableSet.union (IsOpen.measurableSet ?_) (hUo.measurableSet.compl.inter (MeasurableSet.const _))
  refine isOpen_biUnion fun y _ => ?_
  refine ContinuousOn.isOpen_inter_preimage ?_ hUo isOpen_Iio
  refine continuous_eucl.comp_continuousOn ?_
  have hinv : ContinuousOn (fun x : Mt k r => (Matrix.of x)⁻¹) U := by
    have h1 : ∀ x : Mt k r, (Matrix.of x)⁻¹ = ((Matrix.of x).det)⁻¹ • (Matrix.of x).adjugate := by
      intro x; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    simp only [h1]
    refine ContinuousOn.smul (hdetc.continuousOn.inv₀ fun x hx => hx) ?_
    exact (Continuous.matrix_adjugate (continuous_id : Continuous fun x : Mt k r => (x : Matrix _ _ ℂ))).continuousOn
  exact (Continuous.matrix_mulVec (continuous_id : Continuous fun M : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ => M)
    continuous_const).comp_continuousOn hinv
end Formalism.MainNotions.BesselShellMomentBounds

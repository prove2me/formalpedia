-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit.weighted_l1_of_l2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:52:16.686626+00:00
-- url     : https://prove2.me/submissions/d775a593-a995-4fa0-bead-e5a7cd99bae0

import Definitions.hex_82.hex_b8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MeasurableBetGm
import Definitions.hex_32.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproB
import Definitions.hex_e2.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_WeightedL1OfL2
import Theorems.hex_d1.hex_d2.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SquareIntegrabilityOnOrbit_orb_wt_lt_top
import Theorems.hex_2c.hex_0f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SquareIntegrabilityOnOrbit_key
import Theorems.hex_77.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SquareIntegrabilityOnOrbit_closed_GV
import Theorems.hex_02.hex_23.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SquareIntegrabilityOnOrbit_aesm_of_contOn
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0b.hex_67.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_ae_mem_of_haarOn
import Theorems.hex_f5.hex_00.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_gv_inv
import Theorems.hex_10.hex_5a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_gv_inv_mul
import Theorems.hex_3e.hex_dc.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_gv_mul
import Theorems.hex_04.hex_14.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_psiD_norm
import Theorems.hex_c0.hex_f2.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_gN_cont_mt
import Theorems.hex_bc.hex_41.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_gN_nonneg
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
open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit
theorem _root_.solution (h : UnitaryGroupStructuralFacts) (D : RealPlaceData k r Wp Wp) (hD : IsDiag D) (X : SigData k r) (E : Submodule ℂ X.Hs)
    (B : X.Hs →ₗ[ℂ] Wp) {ν : Measure (Mt k r)} (hν : Formalism.MainNotions.S.IsQuotMeas D.μG (muS D) ν)
    (hE : ∀ g ∈ GV k r, ∀ v ∈ E, X.σ g v ∈ E)
    (hB : ∀ h ∈ UWset k r D.z, ∀ m ∈ Nset k r, ∀ v ∈ E, B (X.σ (m * h) v) = psiD D m • D.π h (B v))
    (hc : ∀ v ∈ E, ContinuousOn (fun g => B (X.σ g v)) (GV k r))
    (hL : ∃ C : ℝ, ∀ v ∈ E, ∫⁻ x : Mt k r, ‖B (X.σ (Matrix.of x) v)‖ₑ ^ 2 ∂ν ≤ ENNReal.ofReal (C * ‖v‖ ^ 2)) :
    WeightedL1Bound D X E B := by
  classical
  obtain ⟨C, hC⟩ := hL
  set KK : ℝ≥0∞ := (∫⁻ x, orbL D wt x * wt x ∂D.μG) ^ (1 / 2 : ℝ) with hKK
  have hKK' : KK ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (orb_wt_lt_top h D hD).ne).ne
  refine ⟨Real.sqrt |C| * KK.toReal, fun v hv => ?_⟩
  set G : Set (Mt k r) := {y | (Matrix.of y : Mat k r) ∈ GV k r} with hG
  set u : Mt k r → ℝ≥0∞ := G.piecewise (fun y => ‖B (X.σ (Matrix.of y) v)‖ₑ) (fun _ => 0) with hu
  have hc1 : ContinuousOn (fun y : Mt k r => B (X.σ (Matrix.of y) v)) G := hc v hv
  have hum : Measurable u :=
    (hc1.enorm).measurable_piecewise continuousOn_const (closed_GV h).measurableSet
  have hinv : ∀ p : Mt k r × Mt k r, (Matrix.of p.1 : Mat k r) ∈ UWset k r D.z ∧ (Matrix.of p.2 : Mat k r) ∈ Nset k r →
      ∀ x, u (Gm p x) = u x := by
    intro p hp x
    have hs : sP p ∈ GV k r := gv_mul hp.2.1 hp.1.1
    have e0 : (Matrix.of (Gm p x) : Mat k r) = sP p * Matrix.of x := rfl
    by_cases hx : x ∈ G
    · have hx' : Gm p x ∈ G := gv_mul hs hx
      have hxG : (Matrix.of x : Mat k r) ∈ GV k r := hx
      rw [hu, Set.piecewise_eq_of_mem _ _ _ hx', Set.piecewise_eq_of_mem _ _ _ hx, e0, X.rep.1.2 _ hs _ hxG,
        ContinuousLinearMap.comp_apply]
      have e1 := hB _ hp.1 _ hp.2 _ (hE _ hxG v hv)
      have e2 : ‖B (X.σ (sP p) (X.σ (Matrix.of x) v))‖ = ‖B (X.σ (Matrix.of x) v)‖ := by
        unfold sP; rw [e1, norm_smul, psiD_norm, one_mul, D.π_unitary _ hp.1]
      rw [← ofReal_norm, ← ofReal_norm, e2]
    · have hx' : Gm p x ∉ G := by
        intro hh
        apply hx
        have h2 : (sP p)⁻¹ * (sP p * Matrix.of x) ∈ GV k r := gv_mul (gv_inv hs) hh
        rwa [← Matrix.mul_assoc, gv_inv_mul hs, Matrix.one_mul] at h2
      rw [hu, Set.piecewise_eq_of_notMem _ _ _ hx', Set.piecewise_eq_of_notMem _ _ _ hx]
  have h2 : ∫⁻ x, u x ^ 2 ∂ν ≤ ENNReal.ofReal (Real.sqrt |C| * ‖v‖) ^ 2 := by
    refine le_trans (lintegral_mono fun x => ?_) ((hC v hv).trans ?_)
    · by_cases hx : x ∈ G
      · rw [hu, Set.piecewise_eq_of_mem _ _ _ hx]
      · rw [hu, Set.piecewise_eq_of_notMem _ _ _ hx]; simp
    · rw [← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt (abs_nonneg C)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have h3 : ∫⁻ x, u x * wt x ∂D.μG ≤ ENNReal.ofReal (Real.sqrt |C| * ‖v‖) * KK := by
    refine (key h D hν hum hinv).trans ?_
    gcongr
    calc (∫⁻ x, u x ^ 2 ∂ν) ^ (1 / 2 : ℝ) ≤ (ENNReal.ofReal (Real.sqrt |C| * ‖v‖) ^ 2) ^ (1 / 2 : ℝ) := by gcongr
      _ = ENNReal.ofReal (Real.sqrt |C| * ‖v‖) := by
          rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
  have hnn : 0 ≤ᵐ[D.μG] fun y : Mt k r => gN (Matrix.of y) ^ (-(2 * AB k r)) * ‖B (X.σ (Matrix.of y) v)‖ :=
    Filter.Eventually.of_forall fun y => mul_nonneg (Real.rpow_nonneg (bc_gN_nonneg _) _) (norm_nonneg _)
  have hm : AEStronglyMeasurable
      (fun y : Mt k r => gN (Matrix.of y) ^ (-(2 * AB k r)) * ‖B (X.σ (Matrix.of y) v)‖) D.μG :=
    (bc_gN_cont_mt.measurable.pow_const _).aestronglyMeasurable.mul (aesm_of_contOn h D (hc v hv)).norm
  have h4 : ∫⁻ y : Mt k r, ENNReal.ofReal (gN (Matrix.of y) ^ (-(2 * AB k r)) * ‖B (X.σ (Matrix.of y) v)‖) ∂D.μG =
      ∫⁻ x, u x * wt x ∂D.μG := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_of_haarOn D.haarG] with y hy
    rw [hu, Set.piecewise_eq_of_mem _ _ _ (show y ∈ G from hy),
      ENNReal.ofReal_mul (Real.rpow_nonneg (bc_gN_nonneg _) _), ofReal_norm, mul_comm]
    rfl
  have hfin : ENNReal.ofReal (Real.sqrt |C| * ‖v‖) * KK ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKK'
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hnn).2 (by rw [h4]; exact lt_of_le_of_lt h3 hfin.lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm, h4]
  refine (ENNReal.toReal_mono hfin h3).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; ring
end ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit

-- Prove2me | solution 1 for GlobalTheory.SigmaConj.exists_wE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:15:45.763587+00:00
-- url     : https://prove2.me/submissions/f7556516-6308-48dd-baef-e1dc1c29abfe

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_11.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsMulEqPolynomialWeierstrassP
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_81.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisTaylorSeriesCanonicalOddThetaAll
import Theorems.hex_28.hex_57.Thm_GlobalTheory_SigmaConj_wE_apply
import Theorems.hex_8d.hex_3f.Thm_GlobalTheory_SigmaConj_eq_of_eq_off
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_0b.hex_2e.Thm_GlobalTheory_eventually_ne_notMem_periodLattice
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Topology
open Filter
noncomputable section
open GlobalTheory GlobalTheory.SigmaConj
variable (L : PeriodPair)
namespace GlobalTheory.SigmaConj
theorem _root_.solution {f : Ent} (h00 : f.1 0 = 0) (h1 : deriv f.1 0 = 1) (h0 : ∀ z ∉ L.lattice, f.1 z ≠ 0)
    (hadd : ∀ u ∉ L.lattice, ∀ v ∉ L.lattice, (L.weierstrassP u - L.weierstrassP v) *
      (f.1 u ^ 2 * f.1 v ^ 2) = -(f.1 (u + v) * f.1 (u - v))) :
    ∃ s, ∀ z ∉ L.lattice, (wE s f).1 z = L.weierstrassP z * f.1 z ^ 2 := by
  have hf := Ent.diff f
  have hfc := hf.continuous
  have hf' : Differentiable ℂ (deriv f.1) := Ent.diff (dE f)
  let φ : ℂ → ℂ → ℂ := fun u v =>
    f.1 (u + v) * f.1 (u - v) + L.weierstrassP u * f.1 u ^ 2 * f.1 v ^ 2
  let φ' : ℂ → ℂ → ℂ := fun u v => deriv f.1 (u + v) * f.1 (u - v) - f.1 (u + v) * deriv f.1 (u - v)
    + L.weierstrassP u * f.1 u ^ 2 * (2 * f.1 v * deriv f.1 v)
  have p : ∀ {g : ℂ → ℂ}, Differentiable ℂ g → ∀ u v,
      HasDerivAt (fun v => g (u + v)) (deriv g (u + v)) v := fun hg u v =>
    (hg _).hasDerivAt.comp_const_add u v
  have q : ∀ {g : ℂ → ℂ}, Differentiable ℂ g → ∀ u v,
      HasDerivAt (fun v => g (u - v)) (-deriv g (u - v)) v := fun hg u v =>
    (hg _).hasDerivAt.comp_const_sub u v
  have d1 : ∀ u v, HasDerivAt (φ u) (φ' u v) v := fun u v => by
    have := ((p hf u v).mul (q hf u v)).add
      (((hf v).hasDerivAt.pow 2).const_mul (L.weierstrassP u * f.1 u ^ 2))
    refine HasDerivAt.congr_deriv this ?_
    simp [φ']; ring
  have d2 : ∀ u, HasDerivAt (φ' u) (2 * (f.1 u * deriv (deriv f.1) u - deriv f.1 u ^ 2 +
      L.weierstrassP u * f.1 u ^ 2)) 0 := fun u => by
    have := (((p hf' u 0).mul (q hf u 0)).sub ((p hf u 0).mul (q hf' u 0))).add
      ((((hf 0).hasDerivAt.const_mul 2).mul (hf' 0).hasDerivAt).const_mul
        (L.weierstrassP u * f.1 u ^ 2))
    refine HasDerivAt.congr_deriv this ?_
    simp [h00, h1]; ring
  obtain ⟨u₀, hu₀⟩ := (eventually_ne_notMem_periodLattice L 0).exists
  refine ⟨-(f.1 u₀ * deriv (deriv f.1) u₀ - deriv f.1 u₀ ^ 2 + L.weierstrassP u₀ * f.1 u₀ ^ 2) /
    f.1 u₀ ^ 2, fun u hu => ?_⟩
  have e0 : (fun v => f.1 u₀ ^ 2 * φ u v) = fun v => f.1 u ^ 2 * φ u₀ v :=
    funext (eq_of_eq_off L (by simp only [φ]; fun_prop) (by simp only [φ]; fun_prop) fun v hv => by
      simp only [φ]
      linear_combination f.1 u₀ ^ 2 * hadd u hu v hv - f.1 u ^ 2 * hadd u₀ hu₀ v hv)
  have e1 : (fun v => f.1 u₀ ^ 2 * φ' u v) = fun v => f.1 u ^ 2 * φ' u₀ v :=
    funext fun v => ((d1 u v).const_mul _).unique (e0 ▸ (d1 u₀ v).const_mul _)
  have e2 := ((d2 u).const_mul (f.1 u₀ ^ 2)).unique (e1 ▸ (d2 u₀).const_mul _)
  have := h0 u₀ hu₀
  rw [wE_apply]
  field_simp
  linear_combination (-1 / 2 : ℂ) * e2
end GlobalTheory.SigmaConj

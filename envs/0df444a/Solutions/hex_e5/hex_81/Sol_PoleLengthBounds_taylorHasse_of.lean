-- Prove2me | solution 1 for PoleLengthBounds.taylorHasse_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:44:57.83022+00:00
-- url     : https://prove2.me/submissions/b3c5f806-624c-4863-b71d-e88ceb1f9e9b

import Definitions.hex_0f.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_YmDerivSt
import Definitions.hex_9d.hex_6b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseJidPow
import Definitions.hex_09.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_YmDeriv
import Definitions.hex_d4.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorHasse
import Theorems.hex_65.hex_01.Thm_PoleLengthBounds_THs_mem_smul_top_iff
import Theorems.hex_74.hex_58.Thm_P2M_PoleLengthBounds_THs_smul_eq_mul__11ddbd34b006
import Theorems.hex_e5.hex_0e.Thm_PoleLengthBounds_THs_hs_mul
import Theorems.hex_30.hex_df.Thm_PoleLengthBounds_THs_hs_add
import Theorems.hex_1b.hex_0d.Thm_PoleLengthBounds_THs_hs_sum
import Theorems.hex_c7.hex_e9.Thm_PoleLengthBounds_THs_hs_zero
import Theorems.hex_c9.hex_22.Thm_PoleLengthBounds_THs_mul_mem_J_smul_HK
import Theorems.hex_5c.hex_0f.Thm_PoleLengthBounds_THs_hasse_mem_pow_smul_HK
import Theorems.hex_b1.hex_60.Thm_PoleLengthBounds_THs_ym_mem
import Theorems.hex_e5.hex_fb.Thm_PoleLengthBounds_THs_hasse_mem_HK
import Theorems.hex_b0.hex_db.Thm_PoleLengthBounds_THs_bcol_size
import Theorems.hex_4f.hex_88.Thm_PoleLengthBounds_THs_size_eq_degree
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_70.hex_8a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_reduction_eq_zero_iff_mem_ideal_smul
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PoleLengthBounds
open THs
namespace PoleLengthBounds
theorem _root_.solution (hY : YmDeriv) : TaylorHasse := by
  intro D B P j X ka wL wF G la k x cf hx jj α hα h
  have hk : ∑ i, α i = k := (Finset.Nat.mem_antidiagonalTuple).1 hα
  have hβs : ((bcol (D := D) (j := j) jj α).sum fun _ n => n) = k := by rw [bcol_size, hk]
  have huC : uC G la jj α = toOsK X la G.w (wfr G la jj ^ k) := by
    simp only [uC, map_pow, Finset.prod_pow_eq_pow_sum, hk]
  have hsm : toOsK X la G.w (wfr G la jj ^ k) • toA0K X la G.w wF (cf α) =
      toA0K X la G.w wF ((wfr G la jj ^ k) • cf α) := by
    rw [map_smul]
    exact algebraMap_smul (OsK X la G.w) (wfr G la jj ^ k) (toA0K X la G.w wF (cf α))
  rw [huC, hsm, ← sub_eq_zero, ← map_sub, reduction_eq_zero_iff_mem_ideal_smul, ← pow_one (Jid X la G.w), mem_smul_top_iff,
    Submodule.coe_sub, Submodule.coe_smul, pow_one]
  rw [mem_smul_top_iff, Submodule.coe_sub, Submodule.coe_sum] at hx
  set rr : Lw X la G.w := (x : Lw X la G.w) - ∑ γ ∈ mon D j k, ((ym G la γ • cf γ : ↥(HK X la G.w wF)) : Lw X la G.w)
    with hrr
  have hxe : (x : Lw X la G.w) = rr + ∑ γ ∈ mon D j k, (ym G la γ : Lw X la G.w) * (cf γ : Lw X la G.w) := by
    have e : ∑ γ ∈ mon D j k, ((ym G la γ • cf γ : ↥(HK X la G.w wF)) : Lw X la G.w) =
        ∑ γ ∈ mon D j k, (ym G la γ : Lw X la G.w) * (cf γ : Lw X la G.w) :=
      Finset.sum_congr rfl fun γ _ => by rw [Submodule.coe_smul, smul_eq_mul']
    rw [hrr, e, sub_add_cancel]

  have h1 : hs G la (bcol jj α) rr ∈ Jid X la G.w • HK X la G.w wF := by
    have := hasse_mem_pow_smul_HK G la wF (bcol jj α) (k + 1) rr hx
    rwa [hβs, Nat.add_sub_cancel_left, pow_one] at this

  have h2 : ∀ γ ∈ mon D j k, hs G la (bcol jj α) ((ym G la γ : Lw X la G.w) * (cf γ : Lw X la G.w)) -
      (if γ = α then ((wfr G la jj ^ k : ↥(Frac0 X la G.w)) : Lw X la G.w) * (cf α : Lw X la G.w) else 0) ∈
        Jid X la G.w • HK X la G.w wF := by
    intro γ hγ
    have hγk : ∑ i, γ i = k := (Finset.Nat.mem_antidiagonalTuple).1 hγ
    have hmem : ((bcol jj α, 0) : (Idx D j G.N →₀ ℕ) × (Idx D j G.N →₀ ℕ)) ∈ Finset.HasAntidiagonal.antidiagonal (bcol jj α) := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal, add_zero]
    rw [hs_mul, ← Finset.add_sum_erase _ _ hmem]
    have hYg := hY G la jj γ α (by rw [hγk, hk])
    change hs G la _ _ = _ at hYg
    have htop : hs G la (bcol jj α) (ym G la γ : Lw X la G.w) * hs G la 0 (cf γ : Lw X la G.w) =
        (if γ = α then ((wfr G la jj ^ k : ↥(Frac0 X la G.w)) : Lw X la G.w) * (cf α : Lw X la G.w) else 0) := by
      rw [hYg, hs_zero]
      split_ifs with he
      · subst he; rw [hk]; push_cast; rfl
      · rw [zero_mul]
    simp only at htop ⊢
    rw [htop, add_sub_cancel_left]
    refine Submodule.sum_mem _ fun q hq => ?_
    obtain ⟨hne, hq⟩ := Finset.mem_erase.1 hq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have hq2 : q.2 ≠ 0 := by
      intro h0
      apply hne
      rw [h0, add_zero] at hq
      exact Prod.ext hq h0
    have hdeg : Finsupp.degree q.1 + Finsupp.degree q.2 = k := by
      rw [← map_add, hq, ← size_eq_degree, hβs]
    have hpos : Finsupp.degree q.2 ≠ 0 := fun h0 => hq2 ((Finsupp.degree_eq_zero_iff _).1 h0)
    have hA := hasse_mem_pow_smul_HK G la (wt0 D j) q.1 (∑ i, γ i) _ (ym_mem G la γ)
    rw [hγk, size_eq_degree] at hA
    have hA' : hs G la q.1 (ym G la γ : Lw X la G.w) ∈ Jid X la G.w • HK X la G.w (wt0 D j) :=
      Submodule.smul_mono_left (Ideal.pow_le_self (by omega)) hA
    exact mul_mem_J_smul_HK G la hA' (hasse_mem_HK G la wF q.2 (cf γ).2)
  change hs G la (bcol jj α) (x : Lw X la G.w) - _ ∈ _
  rw [hxe, hs_add, hs_sum]
  have hsum : ∑ γ ∈ mon D j k, (if γ = α then ((wfr G la jj ^ k : ↥(Frac0 X la G.w)) : Lw X la G.w) *
      (cf α : Lw X la G.w) else 0) = (wfr G la jj ^ k : ↥(Frac0 X la G.w)) • (cf α : Lw X la G.w) := by
    rw [Finset.sum_ite_eq', if_pos hα, smul_eq_mul']
  rw [← hsum, add_sub_assoc, ← Finset.sum_sub_distrib]
  exact Submodule.add_mem _ h1 (Submodule.sum_mem _ h2)
end PoleLengthBounds

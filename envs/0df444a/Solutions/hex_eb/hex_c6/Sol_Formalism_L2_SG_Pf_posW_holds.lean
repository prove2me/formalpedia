-- Prove2me | solution 1 for Formalism.L2.SG.Pf.posW_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T12:49:32.618185+00:00
-- url     : https://prove2.me/submissions/6154618e-5bab-4888-a526-b18ff6327216

import Definitions.hex_69.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Corank
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
import Definitions.hex_19.hex_23.Def_Lemmata_GeneralBFactThirdForm_Imports
import Definitions.hex_ee.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ReHermitianCombinationNonpos
import Theorems.hex_6f.hex_e6.Thm_Formalism_L2_SG_Pf_mem_orth_iff_bl
import Theorems.hex_69.hex_2a.Thm_Formalism_L2_SG_Pf_flag_form_zero
import Theorems.hex_aa.hex_7d.Thm_Formalism_L2_SG_Pf_sig_bound
import Theorems.hex_fc.hex_bb.Thm_Formalism_L2_SG_Pf_form_coord
import Theorems.hex_51.hex_09.Thm_Formalism_L2_SG_Pf_cform_sum
import Theorems.hex_8d.hex_fa.Thm_Formalism_L2_SG_Pf_re_hermitian_combination_nonpos
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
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
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace Formalism.L2.SG.Pf
theorem _root_.solution (D : D7) : PosW D := by
  intro T' hT' F' v hv hvX
  have hconj : ∀ (φ : D.host.E →+* ℂ) (a : D.host.E), φ (star a) = starRingEnd ℂ (φ a) :=
    D.sp.cm.cmUnram.2.1
  set t := (VS D).hT v v with ht
  have hvorth := mem_orth_iff_bl.1 hv
  have hzXp : F'.z ∈ F'.Xplus := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have heXp : ∀ a, F'.e a ∈ F'.Xplus := fun a => Submodule.mem_sup_left (Submodule.subset_span ⟨a, rfl⟩)
  have hzv : (VS D).hT F'.z v = 0 := hvorth _ hzXp
  have hvz : (VS D).hT v F'.z = 0 := (VS D).herm.eq_iff.1 hzv
  have hev : ∀ a, (VS D).hT (F'.e a) v = 0 := fun a => hvorth _ (heXp a)
  have hve : ∀ a, (VS D).hT v (F'.e a) = 0 := fun a => (VS D).herm.eq_iff.1 (hev a)
  have hze : ∀ a, (VS D).hT F'.z (F'.e a) = 0 := fun a => (VS D).herm.eq_iff.1 (F'.z_orth a)
  have hT0 : (T' : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 hT'.ne'
  let m : Fin (D.R.rS + 2) → (VS D).V := Fin.cons v (Fin.cons F'.z F'.e)
  have hm : LinearIndependent D.host.E m := by
    rw [linearIndependent_finCons]
    refine ⟨?_, ?_⟩
    · rw [linearIndependent_finCons]
      refine ⟨F'.e_indep, ?_⟩
      intro hz
      have h0 : (VS D).hT F'.z F'.z = 0 := flag_form_zero F' F'.z hzXp F'.z hz
      rw [F'.z_norm] at h0
      exact hT0 (neg_eq_zero.1 h0)
    · intro hvs
      rw [Fin.range_cons, Submodule.span_insert] at hvs
      obtain ⟨a1, ha1, a2, ha2, hsum⟩ := Submodule.mem_sup.1 hvs
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha1
      have h1 : (VS D).hT F'.z v = c * (VS D).hT F'.z F'.z := by
        rw [← hsum, map_add, map_smul, flag_form_zero F' F'.z hzXp a2 ha2, smul_eq_mul, add_zero]
      rw [hzv, F'.z_norm] at h1
      have hc : c = 0 := by
        rcases mul_eq_zero.1 h1.symm with h | h
        · exact h
        · exact absurd (neg_eq_zero.1 h) hT0
      apply hvX
      rw [← hsum, hc, zero_smul, zero_add]
      exact ha2
  have hτ : ∀ τ : D.host.E →+* ℂ, 0 < (τ t).re := by
    intro τ
    by_contra hle'
    have hle : (τ t).re ≤ 0 := not_lt.1 hle'
    letI : Algebra D.host.E ℂ := τ.toAlgebra
    haveI : FaithfulSMul D.host.E ℂ := (faithfulSMul_iff_algebraMap_injective _ _).2 τ.injective
    let c : Fin (D.R.rS + 2) → Fin (VS D).rank → ℂ :=
      fun l => algebraMap D.host.E ℂ ∘ ((VS D).frame.equivFun (m l))
    have hc : LinearIndependent ℂ c := by
      refine linearIndependent_algebraMap_comp_iff.2 ?_
      exact hm.map' (VS D).frame.equivFun.toLinearMap (VS D).frame.equivFun.ker
    have hsig : Formalism.UG.HasSignature ((VS D).gram.map τ) (D.R.k + D.R.rS) (D.R.rS + 1) := by
      have h1 := D.sp.Y_sig 0 τ
      rw [D.sp.baseSpace_signature_eq τ] at h1
      exact h1
    have hneg : ∀ d : Fin (D.R.rS + 2) → ℂ,
        (cform ((VS D).gram.map τ) (∑ l, d l • c l) (∑ l, d l • c l)).re ≤ 0 := by
      intro d
      have hexp : cform ((VS D).gram.map τ) (∑ l, d l • c l) (∑ l, d l • c l) =
          ∑ l, ∑ l', starRingEnd ℂ (d l) * d l' * τ ((VS D).hT (m l) (m l')) := by
        rw [cform_sum]
        refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun l' _ => ?_))
        rw [form_coord (VS D) τ (hconj τ)]
        rfl
      have hexp2 : ∑ l, ∑ l', starRingEnd ℂ (d l) * d l' * τ ((VS D).hT (m l) (m l')) =
          starRingEnd ℂ (d 0) * d 0 * τ t + starRingEnd ℂ (d 1) * d 1 * (-(T' : ℂ)) := by
        simp [Fin.sum_univ_succ, m, hvz, hzv, hve, hev, hze, F'.z_orth, F'.e_iso, F'.z_norm, ht]
      rw [hexp, hexp2]
      exact re_hermitian_combination_nonpos _ _ _ _ hle (Nat.cast_nonneg _)
    have := sig_bound _ hsig c hc hneg
    simp at this
  have key : ((Algebra.trace ℚ D.host.E t : ℚ) : ℂ) = ∑ σ : D.host.E →ₐ[ℚ] ℂ, σ t := by
    rw [← eq_ratCast (algebraMap ℚ ℂ), trace_eq_sum_embeddings (E := ℂ)]
  have key' : ((Algebra.trace ℚ D.host.E t : ℚ) : ℝ) = ∑ σ : D.host.E →ₐ[ℚ] ℂ, (σ t).re := by
    have := congrArg Complex.re key
    rw [Complex.re_sum] at this
    rw [← this]
    simp
  have hpos : 0 < ∑ σ : D.host.E →ₐ[ℚ] ℂ, (σ t).re := by
    let σ0 : D.host.E →ₐ[ℚ] ℂ := IsAlgClosed.lift
    exact Finset.sum_pos (fun σ _ => hτ σ.toRingHom) ⟨σ0, Finset.mem_univ _⟩
  exact_mod_cast key' ▸ hpos
end Formalism.L2.SG.Pf

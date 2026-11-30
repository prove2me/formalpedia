-- Prove2me | solution 1 for PositivityTheory.RgHe3.identity_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T17:02:36.357675+00:00
-- url     : https://prove2.me/submissions/f5bf4877-ebf2-44d1-8d0e-539dc0ce3f1f

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_ec.hex_2e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsEquiv
import Definitions.hex_f6.hex_fa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Arbitrary
import Definitions.hex_64.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrime
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_a8.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_IdentityLemma_IdentityHolds
import Theorems.hex_56.hex_9e.Thm_PositivityTheory_RgHe3_IdentityBound_npq_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_92.hex_e2.Thm_ReciprocityTheory_ChartRestriction_DS_G2_closGen_stable
import Theorems.hex_29.hex_7f.Thm_ReciprocityTheory_ChartRestriction_DS_G2_data_closGen_eq_top
import Theorems.hex_d8.hex_c5.Thm_ReciprocityTheory_ChartRestriction_DS_G2_data_unitary_equiv
import Theorems.hex_6e.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_G2_discrete_series_props_large_gap
import Theorems.hex_72.hex_48.Thm_ReciprocityTheory_ChartRestriction_DS_arb_datum
import Theorems.hex_c3.hex_a4.Thm_ReciprocityTheory_ChartRestriction_DS_casimir_eq_casVal_of_no
import Theorems.hex_36.hex_e3.Thm_ReciprocityTheory_ChartRestriction_DS_closGen_stable
import Theorems.hex_42.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_data_closGen_eq_top
import Theorems.hex_64.hex_eb.Thm_ReciprocityTheory_ChartRestriction_DS_data_unitary_equiv
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
import Theorems.hex_2b.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_isInfUnitary_of_isDerivedOn
import Theorems.hex_b7.hex_c5.Thm_ReciprocityTheory_ChartRestriction_DS_kStable_of_isKStableSub
import Theorems.hex_8d.hex_be.Thm_ReciprocityTheory_ChartRestriction_DS_mir_gapAtLeast_iff
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prFst_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prSnd_apply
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
open Finset Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
namespace PositivityTheory.RgHe3
theorem _root_.solution : Ident := by
  intro n ε H _ _ _ ρ hρ mu h hmu hgap hh V hV hNo H' _ _ _ σ hσ
  have hD := isDerivedOn_smE hρ
  have hE : IsGlRep (smE ε ρ) := hD.glRep
  have hU : IsInfUnitary ε (smE ε ρ) := isInfUnitary_of_isDerivedOn hρ hD
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hstd : StdGap ε mu := ⟨hmu.1, h, hgap, by
    have := IdentityBound.npq_le n ε
    nlinarith⟩
  have hc₁ : ∀ v ∈ V, casimir (smE ε ρ) v = (casVal mu : ℂ) • v :=
    casimir_eq_casVal_of_no hmu.1 hE hU hV hNo
  have hVK₁ : ∀ k ∈ Kset ε, ∀ v ∈ V, ∃ w ∈ V, (w : H) = ρ k v :=
    kStable_of_isKStableSub hρ hD V hV.1 hV.2.1
  have hV₁0 : V ≠ ⊥ := by
    obtain ⟨w, hw, hw0, -⟩ := hV.2.2.2
    intro hb
    rw [hb, Submodule.mem_bot] at hw
    exact hw0 hw
  have hσU : IsURepOn (UJset ε) σ := hσ.2.2.1
  have hcas : CasOnSmooth ε mu σ := by
    have h2n : 2 * (n : ℝ) < h := by nlinarith [pow_nonneg h0 3]
    exact (ReciprocityTheory.ChartRestriction.DS.G2.discrete_series_props_large_gap n ε mu hmu h ((mir_gapAtLeast_iff ε mu h).2 hgap) h2n H' σ hσ).1
  obtain ⟨V₂, hV₂, hV₂0, hVK₂, hc₂⟩ := arb_datum hσ hcas
  have hD₂ := isDerivedOn_smE hσU
  obtain ⟨Uq, hUq⟩ := data_unitary_equiv hstd hρ hD hV hc₁ hVK₁ hV₁0 hσU hD₂ hV₂ hc₂ hVK₂ hV₂0
  have htop : closGen (smE ε σ) V₂ = ⊤ :=
    data_closGen_eq_top hstd hσU hD₂ hV₂ hc₂ hVK₂ hσ.2.2.2.1 hV₂0

  let e₂ : H' ≃ₗᵢ[ℂ] closGen (smE ε σ) V₂ := (LinearIsometryEquiv.ofTop (p := closGen (smE ε σ) V₂) (hp := htop)).symm
  let j : H' →L[ℂ] H := (closGen (smE ε ρ) V).subtypeL.comp (Uq.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    e₂.toContinuousLinearEquiv.toContinuousLinearMap)
  have hj : ∀ x, j x = ((Uq.symm (e₂ x) : closGen (smE ε ρ) V) : H) := fun x => rfl
  have he₂ : ∀ x, ((e₂ x : closGen (smE ε σ) V₂) : H') = x := fun x => by
    show (((LinearIsometryEquiv.ofTop (p := closGen (smE ε σ) V₂) (hp := htop)).symm x : closGen (smE ε σ) V₂) : H') = x
    have := (LinearIsometryEquiv.ofTop (p := closGen (smE ε σ) V₂) (hp := htop)).apply_symm_apply x
    exact this
  refine ⟨j, ?_, ?_⟩
  · intro hj0
    have := hσ.2.1
    obtain ⟨x, hx⟩ := exists_ne (0 : H')
    apply hx
    have h1 : j x = 0 := by rw [hj0]; rfl
    rw [hj] at h1
    have h2 : Uq.symm (e₂ x) = 0 := Subtype.ext h1
    have h3 : e₂ x = 0 := by simpa using congrArg Uq h2
    have h4 := congrArg (fun y : closGen (smE ε σ) V₂ => (y : H')) h3
    simpa [he₂] using h4
  · intro g hg x

    set y : closGen (smE ε ρ) V := Uq.symm (e₂ x) with hy
    have hmem : ρ g (y : H) ∈ closGen (smE ε ρ) V :=
      closGen_stable hstd hρ hD hV hc₁ hVK₁ g hg _ y.2
    let y' : closGen (smE ε ρ) V := ⟨ρ g (y : H), hmem⟩
    have key := hUq g hg y' y rfl
    have e1 : ((Uq y : closGen (smE ε σ) V₂) : H') = x := by
      rw [hy, LinearIsometryEquiv.apply_symm_apply, he₂]
    rw [e1] at key
    have e2 : e₂ (σ g x) = Uq y' := Subtype.ext (by rw [he₂, key])
    rw [hj, hj, e2, LinearIsometryEquiv.symm_apply_apply]
end PositivityTheory.RgHe3

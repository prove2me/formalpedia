-- Prove2me | solution 1 for PI.LocMassTypW.stepOm_ofK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:12:03.472488+00:00
-- url     : https://prove2.me/submissions/bcb30e79-11b5-4768-befc-59968411480e

import Definitions.hex_fa.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_ColumnAdditionFixesTranspose
import Definitions.hex_39.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_IsTopRingTens
import Definitions.hex_a7.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_RightKDef
import Definitions.hex_34.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_OmMeas
import Theorems.hex_58.hex_70.Thm_PI_LocMassTypW_weil_gen
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ff.hex_14.Thm_P2M_PI_LocMassTypW_kv_inv__747b85f33932
import Theorems.hex_31.hex_fa.Thm_P2M_PI_LocMassTypW_kv_mul__a87a3f429537
import Theorems.hex_65.hex_ea.Thm_PI_LocMassTypW_congL_smul
import Theorems.hex_d7.hex_83.Thm_PI_LocMassTypW_congL_symm
import Theorems.hex_af.hex_0c.Thm_PI_LocMassTypW_congL_trans
import Theorems.hex_ea.hex_eb.Thm_PI_LocMassTypW_congruence_mul_mem_iff
import Theorems.hex_1b.hex_91.Thm_PI_LocMassTypW_conj_mem_congruence_iff
import Theorems.hex_b4.hex_b8.Thm_PI_LocMassTypW_locF_smul
import Theorems.hex_eb.hex_4c.Thm_PI_LocMassTypW_mem_congruence_subgroup_iff
import Theorems.hex_af.hex_1b.Thm_PI_LocMassTypW_prim_smul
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
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory NumberField
  IsDedekindDomain
open scoped TensorProduct
namespace PI.LocMassTypW
theorem _root_.solution (hW : StepW) (hM : OmMeas) (hRK : RightK) (hO : LocMassOrdW.OmSF) :
    StepOm := by
  intro F E _ _ _ _ _ σ n J ψ v r g P P' Λ T T' κ μG μS0 μS0' hStd hP hP' hSD hUn hg hgv hN hEta hκ
    hκc hμG hμS0 hC hμS0' hC' hPr hPr' hL ha ha'
  have hH : OmHyp σ J ψ v g P P' Λ T T' κ μG μS0 μS0' :=
    ⟨hStd, hP, hP', hSD, hUn, hg, hgv, hN, hEta, hκ, hκc, hμG, hμS0, hC, hμS0', hC', hPr, hPr', hL, ha, ha'⟩
  obtain ⟨hOmm, hKm, hK1m, hAm, hBm⟩ := hM σ J ψ v g P P' Λ T T' κ μG μS0 μS0' hH
  have := hO σ J ψ v hStd (TFl σ J v P')
  set K := Formalism.L2.SG.TypedSets.Kv σ J Λ v with hKdef
  set K1s := K1 σ J v Λ g P with hK1def
  set X0r := ratTup (F := F) (Fv F v) (F0 P) with hX0r
  set X0r' := ratTup (F := F) (Fv F v) (F0 P') with hX0r'
  set ν := omAt σ J ψ v (TFl σ J v P) with hν
  set ν' := omAt σ J ψ v (TFl σ J v P') with hν'
  set a := μS0 (stabilizerCompact σ J v Λ P) with hadef
  set a' := μS0' (stabilizerCompact σ J v Λ P') with ha'def
  have hcg : CongL (Λ := Λ) g X0r (κ • X0r') := hκc
  have hS0Km : MeasurableSet (stabilizerCompact σ J v Λ P) := measurable_subtype_coe hKm
  have hS0Km' : MeasurableSet (stabilizerCompact σ J v Λ P') := measurable_subtype_coe hKm

  have hWK : ν ((fun c : HA (Fv F v) σ J => c • X0r) '' K) * a = μG K := by
    refine weil_gen σ J v (F0 P) μG μS0 ν hC K hKm (stabilizerCompact σ J v Λ P) hS0Km ?_ hAm
    intro c hc h
    show c * (h : HA (Fv F v) σ J) ∈ K ↔ (h : HA (Fv F v) σ J) ∈ K
    constructor
    · intro hm
      have := kv_mul' (kv_inv' hc) hm
      rwa [← mul_assoc, inv_mul_cancel, one_mul] at this
    · exact kv_mul' hc

  have hWC : ∀ k : HA (Fv F v) σ J,
      ν' ((fun c : HA (Fv F v) σ J => c • X0r') '' {c | k⁻¹ * c * κ⁻¹ ∈ K1s}) * a' = μG K1s := by
    intro k
    have hCm : MeasurableSet {c : HA (Fv F v) σ J | k⁻¹ * c * κ⁻¹ ∈ K1s} :=
      hK1m.preimage ((measurable_const_mul k⁻¹).mul_const κ⁻¹)
    refine (weil_gen σ J v (F0 P') μG μS0' ν' hC' _ hCm (stabilizerCompact σ J v Λ P') hS0Km' ?_ (hBm k)).trans ?_
    swap
    · show μG ((fun c => k⁻¹ * c) ⁻¹' ((fun c => c * κ⁻¹) ⁻¹' K1s)) = μG K1s
      rw [measure_preimage_mul]
      exact hRK σ J ψ v Λ μG hStd hSD hUn hEta hL hμG κ⁻¹ (kv_inv' hκ) K1s hK1m
    · intro c hc h
      show k⁻¹ * (c * (h : HA (Fv F v) σ J)) * κ⁻¹ ∈ K1s ↔ (h : HA (Fv F v) σ J) ∈ K
      rw [show k⁻¹ * (c * (h : HA (Fv F v) σ J)) * κ⁻¹ =
          (k⁻¹ * c * κ⁻¹) * (κ * (h : HA (Fv F v) σ J) * κ⁻¹) by group, congruence_mul_mem_iff hc]
      exact conj_mem_congruence_iff hκ hcg h.2
  have ha0' : a' ≠ 0 ∧ a' ≠ ⊤ := ⟨fun h => ha' (by rw [h]; rfl), fun h => ha' (by rw [h]; rfl)⟩
  have hWC' : ∀ k : HA (Fv F v) σ J,
      ν' ((fun c : HA (Fv F v) σ J => c • X0r') '' {c | k⁻¹ * c * κ⁻¹ ∈ K1s}) = μG K1s / a' := by
    intro k
    rw [ENNReal.eq_div_iff ha0'.1 ha0'.2, mul_comm]
    exact hWC k

  have hae' : ∀ᵐ Y ∂ν', ∃ g2 : HA (Fv F v) σ J, g2 • X0r' = Y := ae_iff.mpr hC'.1
  have hae : ∀ᵐ Y ∂ν, ∃ g1 : HA (Fv F v) σ J, g1 • X0r = Y := ae_iff.mpr hC.1
  have hslice : ∀ x, (∃ g1 : HA (Fv F v) σ J, g1 • X0r = x) →
      ν' (Prod.mk x ⁻¹' OmTyp v Λ g r) =
        ((fun c : HA (Fv F v) σ J => c • X0r) '' K).indicator (fun _ => μG K1s / a') x := by
    intro x ⟨g1, hg1⟩
    by_cases hx : x ∈ (fun c : HA (Fv F v) σ J => c • X0r) '' K
    · rw [Set.indicator_of_mem hx]
      obtain ⟨k, hk, hkx⟩ := hx
      rw [← hWC' k]
      apply measure_congr
      rw [Filter.eventuallyEq_set]
      filter_upwards [hae'] with x' hx'
      obtain ⟨g2, hg2⟩ := hx'
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, hp2, hcong⟩
        rw [← hg2] at hp2
        obtain ⟨k', hk', hk'x⟩ := hW σ J ψ v P' Λ T' hStd hP' hSD hUn hEta hPr' hL g2 hp2
        refine ⟨k', ⟨kv_mul' (kv_mul' (kv_inv' hk) hk') (kv_inv' hκ), ?_⟩, hk'x.trans hg2⟩
        have hc1 : CongL (Λ := Λ) g x x' := hcong
        have h1 := congL_smul (kv_inv' hk) hc1
        rw [← hkx, inv_smul_smul] at h1
        have h2 := congL_smul (kv_mul' (kv_mul' (kv_inv' hk) hk') (kv_inv' hκ)) hcg
        rw [show (k⁻¹ * k' * κ⁻¹) • κ • X0r' = k⁻¹ • x' by
          rw [← mul_smul, show k⁻¹ * k' * κ⁻¹ * κ = k⁻¹ * k' by group, mul_smul, hk'x, hg2]] at h2
        exact congL_trans h1 (congL_symm h2)
      · rintro ⟨c, homogComponent_comm_first_action, rfl⟩
        have hk1 := (mem_congruence_subgroup_iff).1 homogComponent_comm_first_action
        have hcK : c ∈ K := by
          have := kv_mul' (kv_mul' hk hk1.1) hκ
          rwa [show k * (k⁻¹ * c * κ⁻¹) * κ = c by group] at this
        refine ⟨?_, ?_, ?_⟩
        · rw [← hkx, locF_smul]; exact prim_smul hk hPr
        · rw [locF_smul]; exact prim_smul hcK hPr'
        · show CongL (Λ := Λ) g x (c • X0r')
          rw [← hkx, show c = k * ((k⁻¹ * c * κ⁻¹) * κ) by group, mul_smul]
          apply congL_smul hk
          rw [mul_smul]
          exact congL_trans hk1.2 (congL_smul hk1.1 hcg)
    · rw [Set.indicator_of_notMem hx]
      convert measure_empty (μ := ν')
      ext x'
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hp1, _, _⟩
      rw [← hg1] at hp1
      obtain ⟨k, hk, hkx⟩ := hW σ J ψ v P Λ T hStd hP hSD hUn hEta hPr hL g1 hp1
      exact hx ⟨k, hk, hkx.trans hg1⟩
  have hprod : (ν.prod ν') (OmTyp v Λ g r) =
      μG K1s / a' * ν ((fun c : HA (Fv F v) σ J => c • X0r) '' K) := by
    rw [Measure.prod_apply hOmm, ← lintegral_indicator_const hAm]
    apply lintegral_congr_ae
    filter_upwards [hae] with x hx
    exact hslice x hx
  unfold Mv
  rw [hprod, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  congr 1
  calc μG K1s / a' * ν ((fun c : HA (Fv F v) σ J => c • X0r) '' K) * (a * a')
      = (ν ((fun c : HA (Fv F v) σ J => c • X0r) '' K) * a) * (μG K1s / a' * a') := by ring
    _ = μG K * μG K1s := by rw [hWK, ENNReal.div_mul_cancel ha0'.1 ha0'.2]
end PI.LocMassTypW

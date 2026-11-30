-- Prove2me | solution 1 for GlobalTheory.ValZeroSection.exists_forms_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:47:27.691928+00:00
-- url     : https://prove2.me/submissions/b85b4c4c-32a1-486b-84f7-85ed3aebf7ad

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_47.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_ESecPfA
import Definitions.hex_b7.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveSec
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
import Definitions.hex_2a.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ValuationLifting_RApprox
import Definitions.hex_e0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenericSectionPointsInequivalentValuations
import Definitions.hex_98.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveSectionStatement
import Theorems.hex_7c.hex_dd.Thm_GlobalTheory_ValZeroSection_approx_family
import Theorems.hex_3a.hex_18.Thm_GlobalTheory_ValZeroSection_valV_lt_of_nval_lt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_59.hex_72.Thm_Formalism_L2_Pj_vV_mul
import Theorems.hex_d5.hex_78.Thm_Formalism_L2_Pj_valV_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped WithZero
open GlobalTheory GlobalTheory.ValZeroSection
namespace GlobalTheory.ValZeroSection
theorem _root_.solution {P C Wt : Type} [Finite P] (Ω : C → Type) [∀ Z, Field (Ω Z)] (Zc : P → C) (Tt : P → CDVR)
    (ι : ∀ ζ, Ω (Zc ζ) →+* (Tt ζ).Fr) (M : Wt → Type) (e : ∀ Z w, M w → Ω Z) (ev : ∀ ζ w, M w → (Tt ζ).Fr)
    (h1 : ∀ ζ, ∃ a, vV (Tt ζ).V (ι ζ a) = 1)
    (h2 : ∀ ζ w F, e (Zc ζ) w F = 0 → ev ζ w F = 0)
    (h3 : ∀ ζ w F F', ι ζ (e (Zc ζ) w F) * ev ζ w F' = ι ζ (e (Zc ζ) w F') * ev ζ w F)
    (h4 : ∀ ζ ζ', ζ ≠ ζ' → Zc ζ = Zc ζ' → ∃ w F F', ev ζ w F' ≠ 0 ∧ ev ζ' w F' ≠ 0 ∧
      nval (Tt ζ).V 1 (ev ζ w F') < nval (Tt ζ).V 1 (ev ζ w F) ∧
      nval (Tt ζ').V 1 (ev ζ' w F') < nval (Tt ζ').V 1 (ev ζ' w F - ev ζ' w F'))
    (L : ℕ → Wt) (hL : ∀ ζ k, ∃ u : M (L k), ev ζ _ u ≠ 0)
    (hR : ∀ a : ∀ Z, Ω Z, ∃ k, ∃ p q : M (L k), ∀ ζ, e (Zc ζ) _ q ≠ 0 ∧ e (Zc ζ) _ p = a (Zc ζ) * e (Zc ζ) _ q)
    (n : P → ℤ) :
    ∃ k, ∃ p q : M (L k), ∀ ζ, ev ζ _ p ≠ 0 ∧ ev ζ _ q ≠ 0 ∧
      vV (Tt ζ).V (ev ζ _ p) + n ζ = vV (Tt ζ).V (ev ζ _ q) := by
  have hratio : ∀ ζ w F F', ev ζ w F' ≠ 0 → ι ζ (e (Zc ζ) w F / e (Zc ζ) w F') = ev ζ w F / ev ζ w F' := by
    intro ζ w F F' hF'
    have h0 : ι ζ (e (Zc ζ) w F') ≠ 0 := (map_ne_zero _).2 fun h => hF' (h2 ζ w F' h)
    rw [map_div₀, div_eq_div_iff h0 hF', h3, mul_comm]
  obtain ⟨a, ha⟩ := approx_family Ω Zc (fun ζ => (valV (Tt ζ).V).comap (ι ζ))
    (fun ζ => by
      obtain ⟨a, ha⟩ := h1 ζ
      have h0 : ι ζ a ≠ 0 := by
        intro h
        rw [h] at ha
        simp [vV] at ha
      refine ⟨a⁻¹, ?_⟩
      rw [Valuation.comap_apply, map_inv₀, map_inv₀, ← WithZero.exp_log (valV_ne_zero (V := (Tt ζ).V) h0),
        ← WithZero.exp_neg]
      exact congrArg _ ha)
    (fun ζ ζ' hne hZ => by
      obtain ⟨w, F, F', a1, a2, a3, a4⟩ := h4 ζ ζ' hne hZ
      refine ⟨fun Z => e Z w F / e Z w F', ?_, ?_⟩
      · rw [Valuation.comap_apply, hratio ζ w F F' a1, map_div₀]
        exact (div_lt_one₀ (zero_lt_iff.2 (valV_ne_zero a1))).2 (valV_lt_of_nval_lt a1 a3)
      · rw [Valuation.comap_apply, hratio ζ' w F F' a2, map_div₀]
        have := Valuation.map_add_eq_of_lt_left _ (valV_lt_of_nval_lt a2 a4)
        rw [add_sub_cancel] at this
        rw [this, div_self (valV_ne_zero a2)]) (fun ζ => n ζ)
  obtain ⟨k, p, q, hpq⟩ := hR a
  refine ⟨k, p, q, fun ζ => ?_⟩
  obtain ⟨hq0, hp⟩ := hpq ζ
  have ha' : valV (Tt ζ).V (ι ζ (a (Zc ζ))) = WithZero.exp (n ζ) := ha ζ
  have ha0 : ι ζ (a (Zc ζ)) ≠ 0 := by
    intro h
    rw [h, map_zero] at ha'
    exact WithZero.exp_ne_zero ha'.symm
  obtain ⟨u, hu⟩ := hL ζ k
  have hq : ev ζ _ q ≠ 0 := by
    intro h
    have := h3 ζ _ q u
    rw [h, mul_zero] at this
    exact mul_ne_zero ((map_ne_zero _).2 hq0) hu this
  have hr := hratio ζ _ p q hq
  rw [hp, mul_div_cancel_right₀ _ hq0, eq_div_iff hq] at hr
  refine ⟨hr ▸ mul_ne_zero ha0 hq, hq, ?_⟩
  rw [← hr, vV_mul ha0 hq]
  have : vV (Tt ζ).V (ι ζ (a (Zc ζ))) = - n ζ := by rw [vV, ha', WithZero.log_exp]
  omega
end GlobalTheory.ValZeroSection

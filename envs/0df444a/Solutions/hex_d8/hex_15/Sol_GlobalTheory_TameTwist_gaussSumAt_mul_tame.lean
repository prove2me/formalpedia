-- Prove2me | solution 1 for GlobalTheory.TameTwist.gaussSumAt_mul_tame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:31:31.859579+00:00
-- url     : https://prove2.me/submissions/61e2a7bf-8b21-43a8-b228-19c055f62e2e

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TupleConstantsNeZero
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_ca.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateLocalEpsilonFactorMulTameChar
import Theorems.hex_13.hex_59.Thm_GlobalTheory_TameTwist_sum_mul_eq_of_concentrated
import Theorems.hex_61.hex_b9.Thm_GlobalTheory_TameTwist_locK_eq_of_levelLe
import Theorems.hex_0e.hex_63.Thm_GlobalTheory_TameTwist_gaussTerm_mul
import Theorems.hex_9f.hex_01.Thm_GlobalTheory_TameTwist_gaussTerm_mul_one_add
import Theorems.hex_a0.hex_ba.Thm_GlobalTheory_TameTwist_psiAt_mul_congr
import Theorems.hex_25.hex_51.Thm_GlobalTheory_TameTwist_mem_of_psiAt_eq_one
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_05.hex_cc.Thm_GlobalTheory_HeckeEps_gaussTerm_congr
import Theorems.hex_53.hex_57.Thm_GlobalTheory_HeckeEps_out_notMem
import Theorems.hex_aa.hex_5c.Thm_GlobalTheory_HeckeEps_psiAt_add
import Theorems.hex_a4.hex_50.Thm_GlobalTheory_HeckeEps_valuation_sub_le
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_Square_Sq_Twisted_ne_zero
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HeckeEps
open Formalism.L2.Host (unif atFin unif_spec IsUnitAt)
open GlobalTheory GlobalTheory.TameTwist
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.TameTwist
theorem _root_.solution {χ ξ : HChar E} {w : HeightOneSpectrum (𝓞 E)} (hχ : χ.LevelLe w 2) (hξ : ξ.TameAt w) {c : Eˣ}
    (hc : w.valuation E (c : E) = WithZero.exp (-((2 + diffExp w : ℕ) : ℤ))) :
    ∃ x₀ : Eˣ, gaussSumAt (χ * ξ) w 2 c = (((ξ.locK w x₀)⁻¹ : ℂˣ) : ℂ) * gaussSumAt χ w 2 c := by
  classical
  have := w.isMaximal
  have := Fintype.ofFinite (𝓞 E ⧸ w.asIdeal ^ 2)ˣ
  let rep : 𝓞 E ⧸ w.asIdeal ^ 2 → 𝓞 E := fun x => Quotient.out x
  let φ : 𝓞 E ⧸ w.asIdeal ^ 2 →+* 𝓞 E ⧸ w.asIdeal := Ideal.Quotient.factor (Ideal.pow_le_self two_ne_zero)
  let H : Subgroup (𝓞 E ⧸ w.asIdeal ^ 2)ˣ := (Units.map φ.toMonoidHom).ker
  have hrep2 : ∀ x, Ideal.Quotient.mk (w.asIdeal ^ 2) (rep x) = x := fun x => Ideal.Quotient.mk_out x
  have hrep : ∀ x, Ideal.Quotient.mk w.asIdeal (rep x) = φ x := fun x => by
    conv_rhs => rw [← hrep2 x]
    rfl
  have hnm : ∀ u : (𝓞 E ⧸ w.asIdeal ^ 2)ˣ, rep u ∉ w.asIdeal := fun u => out_notMem w two_ne_zero u
  have hv1 : ∀ u : (𝓞 E ⧸ w.asIdeal ^ 2)ˣ, w.valuation E (rep u : E) = 1 := fun u =>
    (w.valuation_eq_one_iff_notMem (K := E)).2 (hnm u)
  have hne : ∀ u : (𝓞 E ⧸ w.asIdeal ^ 2)ˣ, (rep u : E) ≠ 0 := fun u h => by
    have := hv1 u
    rw [h, map_zero] at this
    exact zero_ne_one this

  have hmemH : ∀ u v : (𝓞 E ⧸ w.asIdeal ^ 2)ˣ, u * v⁻¹ ∈ H ↔ rep u - rep v ∈ w.asIdeal := by
    intro u v
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one, ← Ideal.Quotient.eq, hrep, hrep, Units.ext_iff]
    rfl
  have hH' : ∀ u k : (𝓞 E ⧸ w.asIdeal ^ 2)ˣ, k ∈ H → rep (u * k : (𝓞 E ⧸ w.asIdeal ^ 2)ˣ) - rep u ∈ w.asIdeal := by
    intro u k hk
    rw [← hmemH, mul_comm u k, mul_inv_cancel_right]
    exact hk
  let f : (𝓞 E ⧸ w.asIdeal ^ 2)ˣ → ℂ := fun u => gaussTerm χ w c (rep u)
  let g : (𝓞 E ⧸ w.asIdeal ^ 2)ˣ → ℂ := fun u => twInv ξ w (rep u)
  have hg : ∀ u, ∀ k ∈ H, g (u * k) = g u := by
    intro u k hk
    show twInv ξ w (rep ↑(u * k)) = twInv ξ w (rep ↑u)
    rw [twInv, twInv, dif_neg (hne (u * k)), dif_neg (hne u)]
    have hd := valuation_sub_le (E := E) (w := w) (a := 1) (y := rep ↑(u * k)) (y' := rep ↑u)
      (by rw [pow_one]; exact hH' u k hk)
    have hξ1 : ξ.LevelLe w 1 := hξ
    have hd' : w.valuation E (((Units.mk0 _ (hne (u * k)) : Eˣ) : E) - ((Units.mk0 _ (hne u) : Eˣ) : E)) ≤
        WithZero.exp (-((1 : ℕ) : ℤ)) := by
      rw [Units.val_mk0, Units.val_mk0]; exact hd
    have ha : w.valuation E ((Units.mk0 _ (hne (u * k)) : Eˣ) : E) = 1 := by rw [Units.val_mk0]; exact hv1 (u * k)
    have hb : w.valuation E ((Units.mk0 _ (hne u) : Eˣ) : E) = 1 := by rw [Units.val_mk0]; exact hv1 u
    rw [locK_eq_of_levelLe hξ1 ha hb hd']

  have hmult : ∀ (u' h : (𝓞 E ⧸ w.asIdeal ^ 2)ˣ) (z : 𝓞 E) (e : Eˣ), (h : 𝓞 E ⧸ w.asIdeal ^ 2) = Ideal.Quotient.mk _ (1 + z) →
      (e : E) = 1 + z → z ∈ w.asIdeal →
      f (u' * h) = f u' * ((((χ.locK w e)⁻¹ : ℂˣ) : ℂ) * psiAt w (algebraMap E (w.adicCompletion E) ((rep u' : E) * z / c))) := by
    intro u' h z e hh he hz
    have h1 : (1 + z) ∉ w.asIdeal := fun h1 => w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by
      simpa using w.asIdeal.sub_mem h1 hz))
    have h2 : rep u' * (1 + z) ∉ w.asIdeal := fun h2 => (w.isPrime.mem_or_mem h2).elim (hnm u') h1
    have h3 : rep (u' * h : (𝓞 E ⧸ w.asIdeal ^ 2)ˣ) - rep u' * (1 + z) ∈ w.asIdeal ^ 2 := by
      rw [← Ideal.Quotient.eq, hrep2, map_mul, hrep2, ← hh, Units.val_mul]
    simp only [f]
    rw [gaussTerm_congr hχ hc (hnm _) h2 h3,
      show ((rep u' * (1 + z) : 𝓞 E) : E) = (rep u' : E) * (1 + (z : E)) by push_cast; ring]
    exact gaussTerm_mul_one_add χ w c (hne u') e (by rw [he])

  have huniq : ∀ u v : (𝓞 E ⧸ w.asIdeal ^ 2)ˣ,
      (¬ ∃ h ∈ H, ∃ μ : ℂ, μ ≠ 1 ∧ ∀ k ∈ H, f (u * k * h) = μ * f (u * k)) →
      (¬ ∃ h ∈ H, ∃ μ : ℂ, μ ≠ 1 ∧ ∀ k ∈ H, f (v * k * h) = μ * f (v * k)) → u * v⁻¹ ∈ H := by
    intro u v hu hv
    rw [hmemH]
    refine mem_of_psiAt_eq_one hc fun z hz => ?_
    have h1 : (1 + z) ∉ w.asIdeal := fun h1 => w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by
      simpa using w.asIdeal.sub_mem h1 hz))
    have he0 : ((1 + z : 𝓞 E) : E) ≠ 0 := fun h0 => h1 (by
      have : (1 + z : 𝓞 E) = 0 := Subtype.ext h0
      rw [this]; exact w.asIdeal.zero_mem)
    let e : Eˣ := Units.mk0 _ he0
    have he : (e : E) = 1 + (z : E) := by simp [e]
    obtain ⟨h, hh⟩ := Ideal.Quotient.isUnit_mk_pow_of_notMem w.asIdeal (n := 2) h1
    have hhH : h ∈ H := by
      rw [MonoidHom.mem_ker, Units.ext_iff, Units.val_one]
      show φ h = 1
      rw [hh]
      show Ideal.Quotient.mk w.asIdeal (1 + z) = 1
      rw [map_add, map_one, Ideal.Quotient.eq_zero_iff_mem.2 hz, add_zero]

    have key : ∀ u : (𝓞 E ⧸ w.asIdeal ^ 2)ˣ,
        (¬ ∃ h ∈ H, ∃ μ : ℂ, μ ≠ 1 ∧ ∀ k ∈ H, f (u * k * h) = μ * f (u * k)) →
        psiAt w (algebraMap E (w.adicCompletion E) ((rep u : E) * z / c)) = ((χ.locK w e : ℂˣ) : ℂ) := by
      intro u hu
      by_contra hne'
      refine hu ⟨h, hhH, (((χ.locK w e)⁻¹ : ℂˣ) : ℂ) * psiAt w (algebraMap E (w.adicCompletion E) ((rep u : E) * z / c)),
        ?_, fun k hk => ?_⟩
      · intro h1
        apply hne'
        rw [Units.val_inv_eq_inv_val, inv_mul_eq_one₀ (χ.locK w e).ne_zero] at h1
        exact h1.symm
      · rw [hmult (u * k) h z e hh he hz, psiAt_mul_congr hc (hH' u k hk) hz, mul_comm]
    have ev := key v hv
    have eu := key u hu
    have e2 : ((rep u : E) * z / c) = (rep v : E) * z / c + (((rep u - rep v : 𝓞 E) : E) * z / c) := by
      push_cast; ring
    rw [e2, map_add, psiAt_add, ev] at eu
    have := (χ.locK w e).ne_zero
    exact (mul_eq_left₀ this).1 eu
  obtain ⟨u₀, hu₀⟩ := sum_mul_eq_of_concentrated H f g hg huniq
  refine ⟨Units.mk0 _ (hne u₀), ?_⟩
  rw [gaussSumAt, gaussSumAt, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp_rw [gaussTerm_mul]
  have hg0 : g u₀ = (((ξ.locK w (Units.mk0 _ (hne u₀)))⁻¹ : ℂˣ) : ℂ) := by
    simp only [g, twInv, dif_neg (hne u₀)]
  rw [← hg0]
  exact hu₀
end GlobalTheory.TameTwist

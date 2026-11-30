-- Prove2me | solution 1 for GlobalTheory.SkewTrace.exists_skew_perfect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:19:41.993416+00:00
-- url     : https://prove2.me/submissions/ace6ab9f-8a17-411f-b6cb-1c3a8c922013

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_bd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormEqNegOne
import Definitions.hex_70.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceFormDivisibilityCriterion
import Theorems.hex_51.hex_a3.Thm_GlobalTheory_SkewTrace_Jd_ne_zero
import Theorems.hex_15.hex_41.Thm_GlobalTheory_SkewTrace_mem_Jd_iff
import Theorems.hex_8c.hex_a8.Thm_GlobalTheory_SkewTrace_trace_conj
import Theorems.hex_c8.hex_97.Thm_GlobalTheory_SkewTrace_conj_coe
import Theorems.hex_18.hex_aa.Thm_GlobalTheory_SkewTrace_exists_skew_avoid
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val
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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.SkewTrace
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
local notation "cj" => IsCMField.complexConj E
namespace GlobalTheory.SkewTrace
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (N : ℕ), 0 < N →
    ∃ T : 𝓞 E →+ ℤ, (∀ c, T (H.bar c) = - T c) ∧
      ∀ c : 𝓞 E, (∀ d : 𝓞 E, (N : ℤ) ∣ T (c * d)) → ∃ b : 𝓞 E, c = N • b := by
  intro E _ _ _ H N hN
  classical
  have hN0 : (N : 𝓞 E) ≠ 0 := by exact_mod_cast hN.ne'
  have hspan : Ideal.span {(N : 𝓞 E)} ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]; exact hN0
  have hfin := Ideal.finite_factors hspan
  let S : Finset (Ideal (𝓞 E)) := hfin.toFinset.image (fun v => v.asIdeal)
  have hS : ∀ P ∈ S, P.IsMaximal := by
    intro P hP
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hP
    exact v.isMaximal
  have hSmem : ∀ P : Ideal (𝓞 E), P.IsMaximal → (N : 𝓞 E) ∈ P → P ∈ S := by
    intro P hP hNP
    have hPb : P ≠ ⊥ := fun h => hN0 (by rw [h] at hNP; exact (Ideal.mem_bot).1 hNP)
    refine Finset.mem_image.2 ⟨⟨P, hP.isPrime, hPb⟩, ?_, rfl⟩
    rw [Set.Finite.mem_toFinset]
    show P ∣ _
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact hNP
  obtain ⟨x, hxJ, hxs, hxS⟩ := exists_skew_avoid H S hS
  have htr : ∀ c : 𝓞 E, ∃ m : ℤ, Algebra.trace ℚ E (x * c) = m := (mem_Jd_iff x).1 hxJ
  let T : 𝓞 E →+ ℤ :=
    { toFun := fun c => ⌊Algebra.trace ℚ E (x * c)⌋
      map_zero' := by simp
      map_add' := by
        intro a b
        obtain ⟨m1, h1⟩ := htr a
        obtain ⟨m2, h2⟩ := htr b
        obtain ⟨m3, h3⟩ := htr (a + b)
        have e : (m3 : ℚ) = m1 + m2 := by
          rw [← h1, ← h2, ← h3]; push_cast; rw [mul_add, map_add]
        show ⌊Algebra.trace ℚ E (x * ((a + b : 𝓞 E) : E))⌋ = ⌊Algebra.trace ℚ E (x * (a : E))⌋ + ⌊Algebra.trace ℚ E (x * (b : E))⌋
        rw [h1, h2, h3, Int.floor_intCast, Int.floor_intCast, Int.floor_intCast]
        exact_mod_cast e }
  have hT : ∀ c, ((T c : ℤ) : ℚ) = Algebra.trace ℚ E (x * c) := fun c => by
    obtain ⟨m, hm⟩ := htr c
    show ((⌊Algebra.trace ℚ E (x * c)⌋ : ℤ) : ℚ) = _
    rw [hm, Int.floor_intCast]
  refine ⟨T, fun c => ?_, fun c hc => ?_⟩
  · have : ((T (H.bar c) : ℤ) : ℚ) = -((T c : ℤ) : ℚ) := by
      rw [hT, hT]
      have ec : IsCMField.complexConj E (IsCMField.complexConj E x * c) = x * ((H.bar c : 𝓞 E) : E) := by
        rw [map_mul (IsCMField.complexConj E), IsCMField.complexConj_apply_apply, conj_coe H]
      calc Algebra.trace ℚ E (x * ((H.bar c : 𝓞 E) : E))
          = Algebra.trace ℚ E (IsCMField.complexConj E (IsCMField.complexConj E x * c)) := by
            rw [ec]
        _ = Algebra.trace ℚ E (IsCMField.complexConj E x * c) := trace_conj _
        _ = -Algebra.trace ℚ E (x * c) := by rw [hxs, neg_mul, map_neg]
    exact_mod_cast this
  · have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
    have hy : x * c / (N : E) ∈ Jd E := by
      rw [mem_Jd_iff]
      intro d
      obtain ⟨k, hk⟩ := hc d
      refine ⟨k, ?_⟩
      have h1 := hT (c * d)
      rw [hk] at h1
      have e : x * c / (N : E) * d = (N : ℚ)⁻¹ • (x * ((c * d : 𝓞 E) : E)) := by
        rw [Algebra.smul_def]; push_cast; ring
      rw [e, LinearMap.map_smul, ← h1, smul_eq_mul]
      push_cast
      field_simp
    set J := Jd E with hJdef
    have hJ0 : J ≠ 0 := Jd_ne_zero
    have hxc : x * (c : E) ∈ FractionalIdeal.spanSingleton (𝓞 E)⁰ (N : E) * J := by
      have e : x * (c : E) = (N : E) * (x * c / (N : E)) := by
        have : (N : E) ≠ 0 := by exact_mod_cast hN.ne'
        field_simp
      rw [e]
      exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hy
    let I := FractionalIdeal.spanSingleton (𝓞 E)⁰ x * J⁻¹
    have hIle : I ≤ 1 := by
      have h1 : FractionalIdeal.spanSingleton (𝓞 E)⁰ x ≤ J := (FractionalIdeal.spanSingleton_le_iff_mem).2 hxJ
      calc I ≤ J * J⁻¹ := mul_le_mul' h1 le_rfl
        _ = 1 := mul_inv_cancel₀ hJ0
    obtain ⟨I0, hI0⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 hIle
    have hIJ : I * J = FractionalIdeal.spanSingleton (𝓞 E)⁰ x := by
      show FractionalIdeal.spanSingleton (𝓞 E)⁰ x * J⁻¹ * J = _
      rw [mul_assoc, inv_mul_cancel₀ hJ0, mul_one]
    have hI0P : ∀ P ∈ S, ¬ I0 ≤ P := by
      intro P hP hle
      apply hxS P hP
      have h1 := mul_le_mul' ((FractionalIdeal.coeIdeal_le_coeIdeal E).2 hle) (le_refl J)
      rw [hI0, hIJ] at h1
      exact h1 (FractionalIdeal.mem_spanSingleton_self _ x)
    have hcop : I0 ⊔ Ideal.span {(N : 𝓞 E)} = ⊤ := by
      by_contra h
      obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ h
      refine hI0P P (hSmem P hP ?_) (le_sup_left.trans hle)
      exact hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hmul : I0 * Ideal.span {c} ≤ Ideal.span {(N : 𝓞 E)} := by
      rw [← FractionalIdeal.coeIdeal_le_coeIdeal E, FractionalIdeal.coeIdeal_mul, hI0,
        FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton]
      have h1 : FractionalIdeal.spanSingleton (𝓞 E)⁰ x * FractionalIdeal.spanSingleton (𝓞 E)⁰ (c : E) ≤
          FractionalIdeal.spanSingleton (𝓞 E)⁰ (N : E) * J := by
        rw [FractionalIdeal.spanSingleton_mul_spanSingleton, FractionalIdeal.spanSingleton_le_iff_mem]
        exact hxc
      have hc' : algebraMap (𝓞 E) E c = (c : E) := rfl
      have hN' : algebraMap (𝓞 E) E (N : 𝓞 E) = (N : E) := map_natCast _ _
      rw [hc', hN']
      calc FractionalIdeal.spanSingleton (𝓞 E)⁰ x * J⁻¹ * FractionalIdeal.spanSingleton (𝓞 E)⁰ (c : E)
          = (FractionalIdeal.spanSingleton (𝓞 E)⁰ x * FractionalIdeal.spanSingleton (𝓞 E)⁰ (c : E)) * J⁻¹ := by
            rw [mul_right_comm]
        _ ≤ (FractionalIdeal.spanSingleton (𝓞 E)⁰ (N : E) * J) * J⁻¹ := mul_le_mul' h1 le_rfl
        _ = FractionalIdeal.spanSingleton (𝓞 E)⁰ (N : E) := by rw [mul_assoc, mul_inv_cancel₀ hJ0, mul_one]
    have hle : Ideal.span {c} ≤ Ideal.span {(N : 𝓞 E)} := by
      calc Ideal.span {c} = Ideal.span {c} * ⊤ := (Ideal.mul_top _).symm
        _ = Ideal.span {c} * (I0 ⊔ Ideal.span {(N : 𝓞 E)}) := by rw [hcop]
        _ = Ideal.span {c} * I0 ⊔ Ideal.span {c} * Ideal.span {(N : 𝓞 E)} := Ideal.mul_sup _ _ _
        _ ≤ Ideal.span {(N : 𝓞 E)} := sup_le (by rw [mul_comm]; exact hmul) (Ideal.mul_le_inf.trans inf_le_right)
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (hle (Ideal.mem_span_singleton_self c))
    exact ⟨b, by rw [nsmul_eq_mul, ← hb, mul_comm]⟩
end GlobalTheory.SkewTrace

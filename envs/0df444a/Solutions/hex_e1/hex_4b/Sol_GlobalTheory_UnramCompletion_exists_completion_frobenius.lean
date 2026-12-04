-- Prove2me | solution 1 for GlobalTheory.UnramCompletion.exists_completion_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:07:04.959393+00:00
-- url     : https://prove2.me/submissions/97f15370-0720-421b-96fa-b65cdb5e7ffe

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_c7.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfValuedEq
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_d5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrFrobeniusLift
import Theorems.hex_d4.hex_ca.Thm_GlobalTheory_UnramCompletion_intValuation_eq_of_notMem_sq
import Theorems.hex_ed.hex_0b.Thm_GlobalTheory_UnramCompletion_maximalIdeal_eq_span
import Theorems.hex_1a.hex_1c.Thm_GlobalTheory_UnramCompletion_exists_global_approx
import Theorems.hex_59.hex_ab.Thm_GlobalTheory_UnramCompletion_card_quot
import Theorems.hex_df.hex_97.Thm_GlobalTheory_UnramCompletion_ringHom_ext_of_continuous
import Theorems.hex_62.hex_2a.Thm_GlobalTheory_UnramCompletion_exists_ringEquiv
import Theorems.hex_1d.hex_50.Thm_GlobalTheory_UnramCompletion_intAt_iff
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
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_87.hex_24.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_card_quot
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_49.hex_04.Thm_GlobalTheory_Mem_Chr_conjPl_iff_mem
import Theorems.hex_06.hex_4c.Thm_GlobalTheory_SelfDualGenus_isAdicComplete_adicCompletionIntegers
import Theorems.hex_99.hex_df.Thm_GlobalTheory_SelfDualGenus_isUnit_algebraMap_iff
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
open Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
open GlobalTheory GlobalTheory.UnramCompletion
namespace GlobalTheory.UnramCompletion
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (p n : ℕ) (Q : HeightOneSpectrum (𝓞 E)) (φ : E ≃ₐ[ℚ] E), p.Prime → ((p : ℕ) : 𝓞 E) ∈ Q.asIdeal → ((p : ℕ) : 𝓞 E) ∉ Q.asIdeal ^ 2 → (∀ x : 𝓞 E, φ • x - x ^ p ∈ Q.asIdeal) → φ ^ n = 1 → ∃ (W Qq : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsDiscreteValuationRing W) (_ : Field Qq) (_ : Algebra W Qq) (i : E →+* Qq) (σ : Qq ≃+* Qq), IsFractionRing W Qq ∧ Irreducible (p : W) ∧ Nat.card (W ⧸ Ideal.span {(p : W)}) = Nat.card (𝓞 E ⧸ Q.asIdeal) ∧ IsAdicComplete (Ideal.span {(p : W)}) W ∧ (∀ x : W, ∃ y : W, σ (algebraMap W Qq x) = algebraMap W Qq (x ^ p + (p : W) * y)) ∧ σ ^ n = 1 ∧ (∀ x : E, σ (i x) = i (φ x)) ∧ (∀ x : E, Formalism.L2.Col.IntAt Q x ↔ i x ∈ Set.range (algebraMap W Qq)) ∧ ∀ (y : W) (k : ℕ), ∃ (x : 𝓞 E) (z : W), i (x : E) = algebraMap W Qq (y + (p : W) ^ k * z) := by
  intro E _ _ p n Q φ hp h1 h2 hφ hn
  have hπ : Valued.v (((p : ℕ) : Q.adicCompletionIntegers E) : Q.adicCompletion E) = exp (-1 : ℤ) := by
    rw [← map_natCast (algebraMap (𝓞 E) (Q.adicCompletionIntegers E)),
      algebraMap_adicCompletionIntegers_apply, valuedAdicCompletion_eq_valuation',
      valuation_of_algebraMap]
    exact intValuation_eq_of_notMem_sq Q h1 h2
  have hc : Mem.Chr.ConjPl φ.toRingEquiv Q Q := by
    rw [Mem.Chr.conjPl_iff_mem]
    intro x y hxy
    have e : y = φ • x := RingOfIntegers.ext hxy
    rw [e]
    constructor
    · intro hx
      simpa using Q.asIdeal.add_mem (hφ x) (Q.asIdeal.pow_mem_of_mem hx p hp.pos)
    · intro hx
      exact Q.isPrime.mem_of_pow_mem p (by simpa using Q.asIdeal.sub_mem hx (hφ x))
  obtain ⟨σ, σ1, σ2, σ3⟩ := exists_ringEquiv Q φ.toRingEquiv hc
  have hm := maximalIdeal_eq_span Q hπ
  refine ⟨Q.adicCompletionIntegers E, Q.adicCompletion E, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, algebraMap E _, σ, inferInstance, ?_, card_quot Q hπ, ?_, ?_, ?_,
    σ2, ?_, ?_⟩
  · exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 hm
  · rw [← hm]; exact SelfDualGenus.isAdicComplete_adicCompletionIntegers Q
  · intro x
    obtain ⟨a, z, ha⟩ := exists_global_approx Q hπ x 1
    have hz : σ z ∈ Q.adicCompletionIntegers E := (σ3 z).trans_le z.2
    have hx : σ x ∈ Q.adicCompletionIntegers E := (σ3 x).trans_le x.2
    have e1 : algebraMap (𝓞 E) (Q.adicCompletionIntegers E) (φ • a) =
        ⟨σ x, hx⟩ + (p : Q.adicCompletionIntegers E) * ⟨σ z, hz⟩ := by
      apply Subtype.ext
      have := congrArg (fun t : Q.adicCompletionIntegers E => σ t) ha
      simp only [pow_one] at this
      push_cast at this ⊢
      rw [map_add, map_mul, map_natCast] at this
      rw [← this]
      exact (σ2 (a : E)).symm
    have e2 : algebraMap (𝓞 E) (Q.adicCompletionIntegers E) (φ • a - a ^ p) ∈
        Ideal.span {(p : Q.adicCompletionIntegers E)} := by
      rw [← hm, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, SelfDualGenus.isUnit_algebraMap_iff,
        not_not]
      exact hφ a
    have e3 : (⟨σ x, hx⟩ : Q.adicCompletionIntegers E) - x ^ p ∈
        Ideal.span {(p : Q.adicCompletionIntegers E)} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem] at e2 ⊢
      have hp0 : Ideal.Quotient.mk (Ideal.span {(p : Q.adicCompletionIntegers E)})
          (p : Q.adicCompletionIntegers E) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
      rw [map_sub (algebraMap _ _), map_pow (algebraMap _ _), e1, ha, pow_one] at e2
      simp only [map_sub, map_add, map_mul, map_pow, hp0, zero_mul, add_zero] at e2 ⊢
      exact e2
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 e3
    refine ⟨y, ?_⟩
    rw [← hy, add_sub_cancel]
    rfl
  · have key : ∀ m : ℕ, Continuous (σ ^ m : _ ≃+* _) ∧
        ∀ k : E, (σ ^ m : _ ≃+* _) (algebraMap E _ k) = algebraMap E _ ((φ ^ m) k) := by
      intro m
      induction m with
      | zero => exact ⟨continuous_id, fun k => rfl⟩
      | succ m ih =>
        rw [pow_succ', pow_succ']
        refine ⟨σ1.comp ih.1, fun k => ?_⟩
        change σ ((σ ^ m : _ ≃+* _) _) = _
        rw [ih.2, σ2]
        rfl
    refine DFunLike.coe_injective (ringHom_ext_of_continuous Q (key n).1 continuous_id fun k => ?_)
    rw [(key n).2, hn]
    rfl
  · intro x
    rw [intAt_iff, ← valuedAdicCompletion_eq_valuation' Q]
    exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨y, hy⟩ => by
      have : Valued.v (algebraMap _ (Q.adicCompletion E) y) ≤ 1 := y.2
      rwa [hy] at this⟩
  · intro y k
    obtain ⟨x, z, h⟩ := exists_global_approx Q hπ y k
    exact ⟨x, z, by rw [← h]; rfl⟩
end GlobalTheory.UnramCompletion

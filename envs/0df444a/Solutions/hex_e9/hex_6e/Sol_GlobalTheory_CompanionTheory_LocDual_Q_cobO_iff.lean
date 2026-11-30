-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocDual.Q.cobO_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:41:47.322491+00:00
-- url     : https://prove2.me/submissions/15f1da9d-65d6-4253-baf2-2ec93aa0fa2c

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_c9.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TateLocalDualityTopDegree
import Definitions.hex_a3.hex_89.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsPerfectCharacterQuotient
import Definitions.hex_37.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasis
import Definitions.hex_e4.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CyclotomicTwistFiniteModuleCocycle
import Definitions.hex_69.hex_72.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CyclotomicTwistFiniteModuleCoboundaryStatement
import Definitions.hex_24.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CyclotomicCupTwoCochainLocallyConstant
import Definitions.hex_fc.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LatticeOpenCompactNhdsBasisStatement
import Definitions.hex_88.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_DualQOfTopInj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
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
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.Q
namespace GlobalTheory.CompanionTheory.LocDual.Q
theorem _root_.solution : ∀ (G : Type) [Group G] [TopologicalSpace G] (Qp K₀ K : Type) [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    (B BdR : Type) [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR), TopInj PD →
    ∀ (LL : Type) [Field LL] [Algebra Qp LL] [TopologicalSpace LL] (O : Type) [CommRing O]
    [Algebra O LL], GoodO (Qp := Qp) LL O →
    ∀ L1 : Lattice (O := O) (charRep (cycLL PD LL)), L1.T = LinearMap.range (Algebra.linearMap O LL) →
    ∀ (ϖ : O), Irreducible ϖ → ∀ (r : ℕ) (u : G → O),
      (∀ g, algebraMap O LL (u g) = ((cycLL PD LL g : LLˣ) : LL)) →
    ∀ (z : G × G → LL) (zb : G × G → O ⧸ Ideal.span {ϖ ^ r}),
      (∀ x, ∃ a : O, algebraMap O LL a = algebraMap O LL ϖ ^ r * z x ∧ zb x = Ideal.Quotient.mk _ a) →
      (CobO PD L1 z ↔ ∃ f : G → O ⧸ Ideal.span {ϖ ^ r}, IsLocallyConstant f ∧
        ∀ g h, Ideal.Quotient.mk _ (u g) * f h - f (g * h) + f g = zb (g, h)) := by
  intro G _ _ Qp K₀ K _ _ _ _ _ _ _ B BdR _ _ _ _ _ _ _ _ _ _ _ _ PD hTop LL _ _ _ O _ _ hG L1 hL1 ϖ hϖ r u hu z zb hz
  have hG0 : ∃ hO : IsDomain O, @IsDiscreteValuationRing O _ hO ∧ IsFractionRing O LL := hG.1
  haveI hDom : IsDomain O := hG0.choose
  haveI hFrac : IsFractionRing O LL := hG0.choose_spec.2
  have inj := IsFractionRing.injective O LL
  have h0 : algebraMap O LL ϖ ≠ 0 := by
    simpa using inj.ne hϖ.ne_zero
  have h0r : algebraMap O LL ϖ ^ r ≠ 0 := pow_ne_zero _ h0
  have hmem : ∀ y : LL, y ∈ L1.T ↔ ∃ a : O, algebraMap O LL a = y := fun y => by
    rw [hL1]
    rfl
  constructor
  · intro hc
    have hzr : ∀ x, algebraMap O LL ϖ ^ r * z x ∈ L1.T := fun x => by
      obtain ⟨a, ha, -⟩ := hz x
      exact (hmem _).2 ⟨a, ha⟩
    obtain ⟨f, hf1, hf2, hf3⟩ := hTop LL O hG L1 hL1 ϖ hϖ r z hzr hc
    choose o ho using fun g => (hmem _).1 (hf1 g)
    refine ⟨fun g => Ideal.Quotient.mk _ (o g), ?_, ?_⟩
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro g0
      filter_upwards [hf2.eventually_eq g0] with g hg
      obtain ⟨b, hb⟩ := (hmem _).1 ((Submodule.Quotient.eq _).1 hg)
      have h1 : o g - o g0 = ϖ ^ r * b := inj (by
        rw [map_sub, map_mul, map_pow, ho, ho, hb]
        ring)
      refine Ideal.Quotient.eq.2 ?_
      rw [h1]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · intro g h
      obtain ⟨a, ha, hza⟩ := hz (g, h)
      obtain ⟨b, hb⟩ := (hmem _).1 (hf3 (g, h))
      have hb' : algebraMap O LL b =
          ((cycLL PD LL g : LLˣ) : LL) * f h - f (g * h) + f g - z (g, h) := hb
      have h1 : u g * o h - o (g * h) + o g - a = ϖ ^ r * b := inj (by
        simp only [map_sub, map_add, map_mul, map_pow, ho, ha, hu, hb']
        ring)
      rw [hza, ← map_mul, ← map_sub, ← map_add]
      refine Ideal.Quotient.eq.2 ?_
      rw [h1]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · rintro ⟨f, hf, hf2⟩
    choose o ho using fun g => Ideal.Quotient.mk_surjective (f g)
    have hF : ∀ g h b, o g - o h = ϖ ^ r * b → (algebraMap O LL ϖ)⁻¹ ^ r * algebraMap O LL (o g) -
        (algebraMap O LL ϖ)⁻¹ ^ r * algebraMap O LL (o h) = algebraMap O LL b := by
      intro g h b hb
      rw [← mul_sub, ← map_sub, hb, map_mul, map_pow, inv_pow, inv_mul_cancel_left₀ h0r]
    refine Submodule.mem_map.2 ⟨fun g => (Submodule.Quotient.mk
      ((algebraMap O LL ϖ)⁻¹ ^ r * algebraMap O LL (o g)) : LL ⧸ L1.T), ⟨?_, fun _ => trivial⟩, ?_⟩
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro g0
      filter_upwards [hf.eventually_eq g0] with g hg
      rw [← ho g, ← ho g0] at hg
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 hg)
      exact (Submodule.Quotient.eq _).2 ((hmem _).2 ⟨b, (hF g g0 b hb).symm⟩)
    · funext x
      obtain ⟨g, h⟩ := x
      obtain ⟨a, ha, hza⟩ := hz (g, h)
      have h1 := hf2 g h
      rw [hza, ← ho, ← ho, ← ho, ← map_mul, ← map_sub, ← map_add] at h1
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h1)
      have hb2 : algebraMap O LL b = ((cycLL PD LL g : LLˣ) : LL) * ((algebraMap O LL ϖ)⁻¹ ^ r * algebraMap O LL (o h)) -
          (algebraMap O LL ϖ)⁻¹ ^ r * algebraMap O LL (o (g * h)) +
          (algebraMap O LL ϖ)⁻¹ ^ r * algebraMap O LL (o g) - z (g, h) := by
        have h2 := congrArg (algebraMap O LL) hb
        simp only [map_sub, map_add, map_mul, map_pow, ha, hu] at h2
        rw [inv_pow]
        field_simp
        linear_combination -h2
      change (Submodule.Quotient.mk (((cycLL PD LL g : LLˣ) : LL) * ((algebraMap O LL ϖ)⁻¹ ^ r * algebraMap O LL (o h))) : LL ⧸ L1.T) -
        Submodule.Quotient.mk ((algebraMap O LL ϖ)⁻¹ ^ r * algebraMap O LL (o (g * h))) +
        Submodule.Quotient.mk ((algebraMap O LL ϖ)⁻¹ ^ r * algebraMap O LL (o g)) = Submodule.Quotient.mk (z (g, h))
      rw [← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_add]
      exact (Submodule.Quotient.eq _).2 ((hmem _).2 ⟨b, hb2⟩)
end GlobalTheory.CompanionTheory.LocDual.Q

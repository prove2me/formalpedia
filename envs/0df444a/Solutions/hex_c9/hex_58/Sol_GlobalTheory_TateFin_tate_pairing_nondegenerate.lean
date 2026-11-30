-- Prove2me | solution 1 for GlobalTheory.TateFin.tate_pairing_nondegenerate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:28:55.538532+00:00
-- url     : https://prove2.me/submissions/8b72dc6d-7bd3-47d6-9255-a03ed46842da

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_03.hex_42.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_Transport
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_f0.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicProperties
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TatePairingLatticeQuotientsNondegenerate
import Theorems.hex_a9.hex_93.Thm_GlobalTheory_TateFin_nondeg_torsion
import Theorems.hex_44.hex_97.Thm_GlobalTheory_TateFin_exists_pair
import Theorems.hex_96.hex_ae.Thm_GlobalTheory_TateFin_exists_quot_pairing
import Theorems.hex_34.hex_52.Thm_GlobalTheory_TateFin_finite_quot
import Theorems.hex_1a.hex_a7.Thm_GlobalTheory_TateFin_actQ_one
import Theorems.hex_16.hex_39.Thm_GlobalTheory_TateFin_actQ_mul
import Theorems.hex_2e.hex_54.Thm_GlobalTheory_TateFin_actQ_locallyConstant
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e3.hex_b8.Thm_Formalism_MainNotions_BlochKatoDuality_Br_isDualLat1_flip
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_49.hex_7a.Thm_Formalism_RepresentationBoundsCohomology_LOC_exists_pow_smul_mem
import Theorems.hex_27.hex_b7.Thm_GlobalTheory_Cyc_IsCyc_continuous
import Theorems.hex_16.hex_a6.Thm_GlobalTheory_Cyc_TwistLift_continuous_fixingSubgroupEquiv
import Theorems.hex_3a.hex_24.Thm_GlobalTheory_Cyc_TwistLift_continuous_iff_coe
import Theorems.hex_4f.hex_6e.Thm_GlobalTheory_Cyc_TwistLift_isCyc_unique
import Theorems.hex_b9.hex_32.Thm_GlobalTheory_Cyc_isCyc_cycChar
import Theorems.hex_a5.hex_28.Thm_GlobalTheory_GoodCoeff_good_coeff_integers
import Theorems.hex_b0.hex_f7.Thm_GlobalTheory_TateTop_exists_pow_smul_mem
import Theorems.hex_98.hex_db.Thm_GlobalTheory_TateTop_exists_ringHom
import Theorems.hex_51.hex_f8.Thm_ReciprocityTheory_Neutral_Bridge_DualityFor_of_comp
import Theorems.hex_24.hex_48.Thm_ReciprocityTheory_Neutral_Bridge_FinCd2_of_comp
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
open GlobalTheory GlobalTheory.TateFin
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
set_option maxHeartbeats 6400000
open Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Cyc.TwistLift GlobalTheory.TateTop Formalism.MainNotions.BlochKatoDuality.Br
namespace GlobalTheory.TateFin
theorem _root_.solution : Formalism.GaloisCohomology.LocalTateDualityK → ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K : FinExt l) (LL : Type) [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL] (O : Type) [CommRing O] [Algebra O LL], GoodO (Qp := ℚ_[l]) LL O → ∀ L1 : Lattice (O := O) (charRep (cycLL (P.PD K) LL)), L1.T = LinearMap.range (Algebra.linearMap O LL) → ∀ (A A' : GRep ↥(GK K) ℚ_[l] LL O) (LA : Lattice (O := O) A.ρ) (LA' : Lattice (O := O) A'.ρ) (m : A.V →ₗ[LL] A'.V →ₗ[LL] LL), IsDualLat1 (P.PD K) LA LA' m → ∀ (ϖ : O), Irreducible ϖ → ∀ (r : ℕ) (hI : StableSub LA (Ideal.span {ϖ ^ r} • ⊤ : Submodule O ↥LA.T)) (hI' : StableSub LA' (Ideal.span {ϖ ^ r} • ⊤ : Submodule O ↥LA'.T)), (∀ c ∈ quotientCocycles LA _ hI, (∀ c' ∈ quotientCocycles LA' _ hI', CobO (P.PD K) L1 (fun x => (algebraMap O LL ϖ)⁻¹ ^ r * m (Formalism.MainNotions.LocalSituation.liftQ LA _ (c x.1)) (A'.ρ x.1 (Formalism.MainNotions.LocalSituation.liftQ LA' _ (c' x.2))))) → c ∈ BQ LA _ hI) ∧ (∀ c' ∈ quotientCocycles LA' _ hI', (∀ c ∈ quotientCocycles LA _ hI, CobO (P.PD K) L1 (fun x => (algebraMap O LL ϖ)⁻¹ ^ r * m (Formalism.MainNotions.LocalSituation.liftQ LA _ (c x.1)) (A'.ρ x.1 (Formalism.MainNotions.LocalSituation.liftQ LA' _ (c' x.2))))) → c' ∈ BQ LA' _ hI') := by
  intro hT l _ P K LL _ _ _ O _ _ hO L1 hL1 A A' LA LA' m hm ϖ hϖ r hI hI'
  obtain ⟨hΦ1, hΦ2⟩ := continuous_fixingSubgroupEquiv K.1
  set Φ := K.1.fixingSubgroupEquiv with hΦ
  have hcyc : IsCyc P.χQ := P.χQ_cyc
  let χZ : Formalism.GaloisCohomology.GK l K.1 →* ℤ_[l]ˣ := (cyclotomicCharacter (PadicAlgCl l) l).comp
      (MulSemiringAction.toRingAut (Formalism.GaloisCohomology.GK l K.1) (PadicAlgCl l))
  have hχZ : ∀ g, ((χZ g : ℤ_[l]) : ℚ_[l]) = (P.χQ (Φ.symm g : GQ l) : ℚ_[l]) := fun g => by
    rw [isCyc_unique hcyc (isCyc_cycChar l)]; rfl
  have hχc : Continuous fun g => (χZ g : ℤ_[l]) := by
    rw [continuous_iff_coe]
    simp only [hχZ]
    exact hcyc.continuous.comp (continuous_subtype_val.comp hΦ1)
  have hcpt : CompactSpace (GK K) := Φ.symm.surjective.compactSpace hΦ1
  let χ : ↥(GK K) →* ℤ_[l]ˣ := χZ.comp Φ.toMonoidHom
  let e : Formalism.GaloisCohomology.GK l K.1 ≃ₜ* ↥(GK K) :=
    { Φ.symm with continuous_toFun := hΦ1, continuous_invFun := hΦ2 }
  have hD : ∀ (k : ℕ) (M : Type) [AddCommGroup M] [Module (ZMod (l ^ (k + 1))) M] [Finite M]
      [TopologicalSpace M] [DiscreteTopology M]
      (rho : Representation (ZMod (l ^ (k + 1))) ↥(GK K) M) (hrho : ReciprocityTheory.Gal.ContAction rho),
      ReciprocityTheory.Neutral.Bridge.DualityFor (redChar χ (k + 1)) rho hrho := by
    intro k M _ _ _ _ _ rho hrho
    refine ReciprocityTheory.Neutral.Bridge.DualityFor.of_comp e _ hrho ?_
    have h1 : (redChar χ (k + 1)).comp (e : Formalism.GaloisCohomology.GK l K.1 →* ↥(GK K)) =
        Formalism.GaloisCohomology.cycK l K.1 (k + 1) :=
      MonoidHom.ext fun g => congrArg (Formalism.GaloisCohomology.cycK l K.1 (k + 1)) (Φ.apply_symm_apply g)
    rw [h1]
    exact hT l K.1 K.2 (k + 1) M _ (Nat.succ_pos _) (ReciprocityTheory.Neutral.Bridge.contAction_comp e hrho)
  obtain ⟨ι, hι⟩ := exists_ringHom hO
  let : Module ℤ_[l] (LL ⧸ L1.T) := Module.compHom _ ι
  have hs : ∀ (a : ℤ_[l]) (x : LL), a • (Submodule.Quotient.mk x : LL ⧸ L1.T) =
      Submodule.Quotient.mk (algebraMap ℚ_[l] LL a * x) := fun a x => by
    rw [← hι, ← Algebra.smul_def]
    rfl
  have htor : ∀ x : LL ⧸ L1.T, ∃ n : ℕ, (l : ℤ_[l]) ^ n • x = 0 := fun x => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨n, hn⟩ := exists_pow_smul_mem hO x
    refine ⟨n, ?_⟩
    rw [hs, Submodule.Quotient.mk_eq_zero, hL1]
    simpa using hn 1
  have hχL : ∀ g, ((cycLL (P.PD K) LL g : LLˣ) : LL) = algebraMap ℚ_[l] LL (χ g : ℤ_[l]) := fun g => by
    have h1 := hχZ (Φ g)
    rw [show Φ.symm (Φ g) = g from Φ.symm_apply_apply g, ← P.PD_χ K g] at h1
    change algebraMap ℚ_[l] LL ((P.PD K).χ g : ℚ_[l]) = _
    rw [← h1]
    rfl
  have hact : ∀ g (x : LL ⧸ L1.T), repD L1 g x = (χ g : ℤ_[l]) • x := fun g x => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [hs, ← hχL]
    rfl
  obtain ⟨n, hn⟩ := exists_pow_smul_mem hO ((algebraMap O LL ϖ)⁻¹ ^ r)
  have hfin := (GlobalTheory.GoodCoeff.good_coeff_integers l LL O hO).2.2.1 n
  obtain ⟨⟨hDom, hDVR, hFr⟩, -, -, htr, hopen⟩ := hO
  have hinj := IsFractionRing.injective O LL
  have hπ : algebraMap O LL ϖ ≠ 0 := (map_ne_zero_iff _ hinj).2 hϖ.ne_zero
  have hln : ((l : ℕ) : O) ^ n ∈ Ideal.span {ϖ ^ r} := by
    obtain ⟨o, ho⟩ := hn 1
    refine Ideal.mem_span_singleton'.2 ⟨o, hinj ?_⟩
    rw [map_mul, ho, mul_assoc, map_pow (algebraMap O LL), ← mul_pow, inv_mul_cancel₀ hπ]
    simp
  have : Finite (O ⧸ Ideal.span {ϖ ^ r}) := Finite.of_surjective _
    (Ideal.Quotient.factor_surjective ((Ideal.span_singleton_le_iff_mem _).2 hln))
  have := finite_quot LA.T LA.fg (Ideal.span {ϖ ^ r})
  have := finite_quot LA'.T LA'.fg (Ideal.span {ϖ ^ r})
  have hkill : ∀ (B : GRep ↥(GK K) ℚ_[l] LL O) (L : Lattice (O := O) B.ρ)
      (x : L.T ⧸ (Ideal.span {ϖ ^ r} • ⊤ : Submodule O L.T)), l ^ n • x = 0 := fun B L x => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Nat.cast_smul_eq_nsmul O, Nat.cast_pow, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hln trivial
  obtain ⟨β, hβ⟩ := exists_quot_pairing LA.T LA'.T m (fun x hx y hy => (hm.2 y).1 hy x hx)
    hϖ.ne_zero r L1.T hL1
  have hcup : ∀ (g : ↥(GK K)) x y, (Submodule.Quotient.mk ((algebraMap O LL ϖ)⁻¹ ^ r *
      m (liftQ LA _ x) (A'.ρ g (liftQ LA' _ y))) : LL ⧸ L1.T) = β x (actQ LA' _ hI' g y) := by
    intro g x y
    conv_rhs => rw [← (Submodule.Quotient.mk_surjective _ x).choose_spec,
      ← (Submodule.Quotient.mk_surjective _ y).choose_spec]
    exact (hβ _ (actT LA' g _)).symm
  have hcob : ∀ (c : ↥(GK K) → _) (c' : ↥(GK K) → _), CobO (P.PD K) L1 (fun x =>
      (algebraMap O LL ϖ)⁻¹ ^ r * m (liftQ LA _ (c x.1)) (A'.ρ x.1 (liftQ LA' _ (c' x.2)))) →
      ∃ b : ↥(GK K) → LL ⧸ L1.T, IsLocallyConstant b ∧
        ∀ p : ↥(GK K) × ↥(GK K), β (c p.1) (actQ LA' _ hI' p.1 (c' p.2)) = GlobalTheory.TateTop.cob χ b p := by
    rintro c c' ⟨b, hb, hbe⟩
    refine ⟨b, hb.1, fun p => ?_⟩
    rw [← hcup, GlobalTheory.TateTop.cob, ← hact]
    exact (congrFun hbe p).symm
  have he : ∀ g x y, β (actQ LA _ hI g x) (actQ LA' _ hI' g y) = (χ g : ℤ_[l]) • β x y := by
    intro g x y
    obtain ⟨t, ht⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨t', ht'⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← ht, ← ht']
    refine (hβ (actT LA g t) (actT LA' g t')).trans ?_
    rw [hβ, hs, ← hχL, mul_left_comm, ← hm.1.1]
    rfl
  have hs0 : (Submodule.Quotient.mk (algebraMap O LL ϖ)⁻¹ : LL ⧸ L1.T) ≠ 0 := fun h => by
    rw [Submodule.Quotient.mk_eq_zero, hL1] at h
    obtain ⟨o, ho⟩ := h
    refine hϖ.not_isUnit (IsUnit.of_mul_eq_one o (hinj ?_))
    rw [map_mul, map_one, show algebraMap O LL o = _ from ho, mul_inv_cancel₀ hπ]
  have hβ1 : ∀ x, x ≠ 0 → ∃ y, β x y = Submodule.Quotient.mk (algebraMap O LL ϖ)⁻¹ := fun x hx => by
    obtain ⟨t, ht⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, hy⟩ := exists_pair LA.T LA'.T m
      (fun v hv => ((isDualLat1_flip (P.PD K) hm).2 v).2 hv) hϖ r t
      fun h => hx (ht.symm.trans ((Submodule.Quotient.mk_eq_zero _).2 h))
    exact ⟨Submodule.Quotient.mk y, by rw [← ht, hβ, hy]⟩
  have hβ2 : ∀ y, y ≠ 0 → ∃ x, β x y = Submodule.Quotient.mk (algebraMap O LL ϖ)⁻¹ := fun y hy => by
    obtain ⟨t, ht⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨x, hx⟩ := exists_pair LA'.T LA.T m.flip (fun v hv => (hm.2 v).2 hv) hϖ r t
      fun h => hy (ht.symm.trans ((Submodule.Quotient.mk_eq_zero _).2 h))
    exact ⟨Submodule.Quotient.mk x, by rw [← ht, hβ]; exact congrArg _ hx⟩
  obtain ⟨H1, H2⟩ := @nondeg_torsion l _ (GK K) _ _ hcpt _ χ (hχc.comp hΦ2) hD _ _ _ _ _ _ _ _ _ htor n
    (hkill A LA) (hkill A' LA') (fun g => actQ LA _ hI g)
    (fun g => (actQ LA' _ hI' g).toAddMonoidHom) (actQ_one LA' _ hI') (actQ_mul LA' _ hI')
    (actQ_locallyConstant hopen A' LA' hϖ.ne_zero r hI') β he _ hs0 hβ1 hβ2
  refine ⟨fun c hc H => ?_, fun c' hc' H => ?_⟩
  · obtain ⟨x, hx⟩ := H1 c hc.1 hc.2 fun c' h1 h2 => hcob c c' (H c' ⟨h1, h2⟩)
    exact ⟨x, funext fun g => (hx g).symm⟩
  · obtain ⟨y, hy⟩ := H2 c' hc'.1 hc'.2 fun c h1 h2 => hcob c c' (H c ⟨h1, h2⟩)
    exact ⟨y, funext fun g => (hy g).symm⟩
end GlobalTheory.TateFin

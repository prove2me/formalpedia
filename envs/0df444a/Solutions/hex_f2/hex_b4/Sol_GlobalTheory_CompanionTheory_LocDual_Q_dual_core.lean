-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocDual.Q.dual_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:20:41.681268+00:00
-- url     : https://prove2.me/submissions/7708fe2c-9abb-4472-8940-7f20eabeb962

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
import Theorems.hex_60.hex_d0.Thm_GlobalTheory_CompanionTheory_LocDual_Q_pairing_exists
import Theorems.hex_e9.hex_6e.Thm_GlobalTheory_CompanionTheory_LocDual_Q_cobO_iff
import Theorems.hex_64.hex_18.Thm_GlobalTheory_CompanionTheory_LocDual_Q_cob_of_chars
import Theorems.hex_de.hex_16.Thm_GlobalTheory_CompanionTheory_LocDual_Q_char_mul
import Theorems.hex_5b.hex_a4.Thm_GlobalTheory_CompanionTheory_LocDual_Q_actQ_mk
import Theorems.hex_5a.hex_05.Thm_GlobalTheory_CompanionTheory_LocDual_Q_actQ_one
import Theorems.hex_3c.hex_51.Thm_GlobalTheory_CompanionTheory_LocDual_Q_actQ_mul
import Theorems.hex_89.hex_a1.Thm_GlobalTheory_CompanionTheory_LocDual_Q_liftQ_spec
import Theorems.hex_12.hex_9b.Thm_GlobalTheory_CompanionTheory_LocDual_Q_smul_quot
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_8f.hex_b3.Thm_GlobalTheory_TateTop_Gen_congr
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
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
set_option maxHeartbeats 1000000
namespace GlobalTheory.CompanionTheory.LocDual.Q
theorem _root_.solution (PD : PeriodData G Qp K₀ K B BdR) (hTop : TopInj PD)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] {O : Type} [CommRing O] [IsDomain O]
    [Algebra O LL] [IsFractionRing O LL] (hG : GoodO (Qp := Qp) LL O)
    (L1 : Lattice (O := O) (charRep (cycLL PD LL))) (hL1 : L1.T = LinearMap.range (Algebra.linearMap O LL))
    (A A' : GRep G Qp LL O) (LA : Lattice (O := O) A.ρ) (LA' : Lattice (O := O) A'.ρ)
    (P : A.V →ₗ[LL] A'.V →ₗ[LL] LL) (hdual : IsDualLat1 PD LA LA' P)
    (hdual' : ∀ x, x ∈ LA.T ↔ ∀ y ∈ LA'.T, ∃ a : O, P x y = algebraMap O LL a)
    (ϖ : O) (hϖ : Irreducible ϖ) (r : ℕ)
    (hI : StableSub LA (Ideal.span {ϖ ^ r} • ⊤ : Submodule O ↥LA.T))
    (hI' : StableSub LA' (Ideal.span {ϖ ^ r} • ⊤ : Submodule O ↥LA'.T))
    (hFM : Finite (O ⧸ Ideal.span {ϖ ^ r}))
    (hFW : Finite (↥LA.T ⧸ (Ideal.span {ϖ ^ r} • ⊤ : Submodule O ↥LA.T)))
    (hFW' : Finite (↥LA'.T ⧸ (Ideal.span {ϖ ^ r} • ⊤ : Submodule O ↥LA'.T)))
    (N : ℕ) (hlO : (N : O) ∈ Ideal.span {ϖ ^ r}) (χ : G →* (ZMod N)ˣ)
    (ψ₀ : (O ⧸ Ideal.span {ϖ ^ r}) →+ ZMod N) (hψ1 : ∀ x, (∀ o, ψ₀ (o * x) = 0) → x = 0)
    (hψ2 : ∀ ψ : (O ⧸ Ideal.span {ϖ ^ r}) →+ ZMod N, ∃ o, ∀ x, ψ x = ψ₀ (o * x))
    (u : G → O) (hu : ∀ g, algebraMap O LL (u g) = ((cycLL PD LL g : LLˣ) : LL))
    (hk : ∀ g, ∃ k : ℕ, (k : ZMod N) = (χ g : ZMod N) ∧ (k : O) - u g ∈ Ideal.span {ϖ ^ r})
    (halc : ∀ m, IsLocallyConstant fun g => actQ LA _ hI g m)
    (halc' : ∀ m, IsLocallyConstant fun g => actQ LA' _ hI' g m)
    (hC : TopChars G N χ) (hL : PairLeft G N χ) (hR : PairRight G N χ) :
    (∀ S, BQ LA _ hI ≤ S → S ≤ quotientCocycles LA _ hI → ∀ c ∈ quotientCocycles LA _ hI,
      (∀ c' ∈ quotientCocycles LA' _ hI', (∀ s ∈ S, CobO PD L1 (cupQ LA LA' P ϖ r s c')) →
        CobO PD L1 (cupQ LA LA' P ϖ r c c')) → c ∈ S) ∧
    (∀ S', BQ LA' _ hI' ≤ S' → S' ≤ quotientCocycles LA' _ hI' → ∀ c' ∈ quotientCocycles LA' _ hI',
      (∀ c ∈ quotientCocycles LA _ hI, (∀ s ∈ S', CobO PD L1 (cupQ LA LA' P ϖ r c s)) →
        CobO PD L1 (cupQ LA LA' P ϖ r c c')) → c' ∈ S') := by
  obtain ⟨pm, hpm, hpl, hpr⟩ := pairing_exists LL O A.V A'.V LA.T LA'.T P ϖ hϖ.ne_zero r hdual.2 hdual'
  have hψu : ∀ g (x : O ⧸ Ideal.span {ϖ ^ r}), ψ₀ (Ideal.Quotient.mk _ (u g) * x) = (χ g : ZMod N) * ψ₀ x :=
    fun g x => char_mul _ ψ₀ (u g) _ (hk g) x
  have heq : ∀ g x y, pm (actQ LA _ hI g x) (actQ LA' _ hI' g y) = Ideal.Quotient.mk _ (u g) * pm x y := by
    intro g x y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨b, hb⟩ := (hdual.2 _).1 y.2 _ x.2
    rw [actQ_mk, actQ_mk, hpm x y b hb, ← map_mul]
    apply hpm
    change P (A.ρ g x) (A'.ρ g y) = _
    rw [hdual.1.1 g x y, hb, map_mul, hu g]
  let Pz : (↥LA.T ⧸ (Ideal.span {ϖ ^ r} • ⊤ : Submodule O ↥LA.T)) →+
      (↥LA'.T ⧸ (Ideal.span {ϖ ^ r} • ⊤ : Submodule O ↥LA'.T)) →+ ZMod N :=
    { toFun := fun x => ψ₀.comp (pm x).toAddMonoidHom
      map_zero' := AddMonoidHom.ext fun y => by simp
      map_add' := fun a b => AddMonoidHom.ext fun y => by simp }
  have hPz : ∀ x y, Pz x y = ψ₀ (pm x y) := fun _ _ => rfl
  have hPl : ∀ x, (∀ y, Pz x y = 0) → x = 0 := by
    intro x hx
    apply hpl
    intro y
    apply hψ1
    intro o
    obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective o
    rw [← smul_quot, ← map_smul]
    exact hx _
  have hPr : ∀ y, (∀ x, Pz x y = 0) → y = 0 := by
    intro y hy
    apply hpr
    intro x
    apply hψ1
    intro o
    obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective o
    rw [← smul_quot, ← LinearMap.smul_apply, ← map_smul]
    exact hy _
  have key : ∀ c ∈ quotientCocycles LA _ hI, ∀ c' ∈ quotientCocycles LA' _ hI', (CobO PD L1 (cupQ LA LA' P ϖ r c c') ↔
      ∀ o : O, ∃ f : G → ZMod N, IsLocallyConstant f ∧ ∀ g h,
        (χ g : ZMod N) * f h - f (g * h) + f g =
          ψ₀ (Ideal.Quotient.mk _ o * pm (c g) (actQ LA' _ hI' g (c' h)))) := by
    intro c hc c' hc'
    have hz : ∀ x : G × G, ∃ a : O, algebraMap O LL a =
        algebraMap O LL ϖ ^ r * cupQ LA LA' P ϖ r c c' x ∧
        pm (c x.1) (actQ LA' _ hI' x.1 (c' x.2)) = Ideal.Quotient.mk _ a := by
      intro x
      obtain ⟨xh, hx1, hx2⟩ := liftQ_spec LA _ (c x.1)
      obtain ⟨yh, hy1, hy2⟩ := liftQ_spec LA' _ (c' x.2)
      obtain ⟨b, hb⟩ := (hdual.2 _).1 (actT LA' x.1 yh).2 _ xh.2
      refine ⟨b, ?_, ?_⟩
      · have h0 : algebraMap O LL ϖ ≠ 0 := by
          simpa using (IsFractionRing.injective O LL).ne hϖ.ne_zero
        have h1 : cupQ LA LA' P ϖ r c c' x = (algebraMap O LL ϖ)⁻¹ ^ r * algebraMap O LL b := by
          rw [← hb]
          simp only [cupQ, ← hx1, ← hy1]
          rfl
        rw [h1, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ h0)]
      · rw [← hx2, ← hy2, actQ_mk]
        exact hpm _ _ _ hb
    refine (cobO_iff G Qp K₀ K B BdR PD hTop LL O hG L1 hL1 ϖ hϖ r u hu (cupQ LA LA' P ϖ r c c')
      (fun x => pm (c x.1) (actQ LA' _ hI' x.1 (c' x.2))) hz).trans ?_
    constructor
    · rintro ⟨f, hf, hf2⟩ o
      refine ⟨fun g => ψ₀ (Ideal.Quotient.mk _ o * f g), hf.comp (fun y => ψ₀ (Ideal.Quotient.mk _ o * y)), fun g h => ?_⟩
      have h1 := hf2 g h
      simp only at h1
      rw [← h1, ← hψu, ← map_sub, ← map_add]
      congr 1
      ring
    · intro hall
      refine cob_of_chars hC _ hlO u hk (fun x => pm (c x.1) (actQ LA' _ hI' x.1 (c' x.2))) ?_ ?_ ?_
      · rw [IsLocallyConstant.iff_eventually_eq]
        intro x
        have h1 := (continuous_fst.tendsto x).eventually (hc.1.eventually_eq x.1)
        have h2 := (continuous_fst.tendsto x).eventually ((halc' (c' x.2)).eventually_eq x.1)
        have h3 := (continuous_snd.tendsto x).eventually (hc'.1.eventually_eq x.2)
        filter_upwards [h1, h2, h3] with y a1 a2 a3
        simp only [a1, a3, a2]
      · intro g h k
        simp only
        rw [← heq, actQ_mul, hc.2 g h, hc'.2 h k, map_add, map_add, map_add, LinearMap.add_apply]
        ring
      · intro ψ
        obtain ⟨o, ho⟩ := hψ2 ψ
        obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective o
        obtain ⟨f, hf, hf2⟩ := hall o
        exact ⟨f, hf, fun g h => by rw [hf2, ho]⟩
  refine ⟨?_, ?_⟩
  · intro S hBS hSZ c hc hyp
    refine hL _ (fun g => (actQ LA _ hI g).toAddMonoidHom)
      (fun m => actQ_one LA _ hI m) (fun g h m => actQ_mul LA _ hI g h m) halc
      _ (fun g => (actQ LA' _ hI' g).toAddMonoidHom)
      (fun m => actQ_one LA' _ hI' m) (fun g h m => actQ_mul LA' _ hI' g h m) halc'
      Pz hPl hPr (fun g x y => ?_) S.toAddSubgroup ?_ (fun s hs => hSZ hs) c hc ?_
    · simp only [hPz, LinearMap.toAddMonoidHom_coe]
      rw [heq, hψu]
    · intro m
      exact hBS ⟨m, rfl⟩
    · intro c' hc' hs
      have hcob : CobO PD L1 (cupQ LA LA' P ϖ r c c') := by
        refine hyp c' hc' fun s hsS => (key s (hSZ hsS) c' hc').2 fun o => ?_
        obtain ⟨f, hf, hf2⟩ := hs (o • s) (S.smul_mem o hsS)
        refine ⟨f, hf, fun g h => ?_⟩
        rw [hf2, hPz, Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_quot]
        rfl
      obtain ⟨f, hf, hf2⟩ := (key c hc c' hc').1 hcob 1
      refine ⟨f, hf, fun g h => ?_⟩
      rw [hf2, map_one, one_mul]
      rfl
  · intro S hBS hSZ c' hc' hyp
    refine hR _ (fun g => (actQ LA _ hI g).toAddMonoidHom)
      (fun m => actQ_one LA _ hI m) (fun g h m => actQ_mul LA _ hI g h m) halc
      _ (fun g => (actQ LA' _ hI' g).toAddMonoidHom)
      (fun m => actQ_one LA' _ hI' m) (fun g h m => actQ_mul LA' _ hI' g h m) halc'
      Pz hPl hPr (fun g x y => ?_) S.toAddSubgroup ?_ (fun s hs => hSZ hs) c' hc' ?_
    · simp only [hPz, LinearMap.toAddMonoidHom_coe]
      rw [heq, hψu]
    · intro m
      exact hBS ⟨m, rfl⟩
    · intro c hc hs
      have hcob : CobO PD L1 (cupQ LA LA' P ϖ r c c') := by
        refine hyp c hc fun s hsS => (key c hc s (hSZ hsS)).2 fun o => ?_
        obtain ⟨f, hf, hf2⟩ := hs (o • s) (S.smul_mem o hsS)
        refine ⟨f, hf, fun g h => ?_⟩
        rw [hf2, hPz]
        change ψ₀ (pm (c g) (actQ LA' _ hI' g (o • s h))) = _
        rw [map_smul, map_smul, smul_quot]
      obtain ⟨f, hf, hf2⟩ := (key c hc c' hc').1 hcob 1
      refine ⟨f, hf, fun g h => ?_⟩
      rw [hf2, map_one, one_mul]
      rfl
end GlobalTheory.CompanionTheory.LocDual.Q

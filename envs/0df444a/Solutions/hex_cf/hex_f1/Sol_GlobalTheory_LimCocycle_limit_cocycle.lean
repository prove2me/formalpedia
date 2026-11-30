-- Prove2me | solution 1 for GlobalTheory.LimCocycle.limit_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:47:48.153622+00:00
-- url     : https://prove2.me/submissions/91274c53-0dd4-470f-8515-5b23071dca0b

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_21.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicPropertiesStatement
import Definitions.hex_67.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLimitCocycleOfCompatibleModPow
import Theorems.hex_28.hex_a7.Thm_GlobalTheory_LimCocycle_eventually_smul_mem
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_LimCocycle_isCompact_of_fg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e7.hex_24.Thm_GlobalTheory_T_coefficient_ring_integers_compact_adic_properties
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open Filter Topology Pointwise
open GlobalTheory GlobalTheory.LimCocycle
namespace GlobalTheory.LimCocycle
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (LL : Type) [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL] (O : Type) [CommRing O] [Algebra O LL], GoodO (Qp := ℚ_[l]) LL O → ∀ (A : GRep ↥(GK K) ℚ_[l] LL O) (LA : Lattice (O := O) A.ρ) (ϖ : O), Irreducible ϖ → ∀ (hI : ∀ n : ℕ, StableSub LA (Ideal.span {ϖ ^ n} • ⊤ : Submodule O ↥LA.T)) (w : ℕ → ↥(GK K) → ↥LA.T), (∀ n, (fun g => (Submodule.Quotient.mk (w n g) : ↥LA.T ⧸ (Ideal.span {ϖ ^ n} • ⊤ : Submodule O ↥LA.T))) ∈ quotientCocycles LA _ (hI n)) → (∀ n g, w (n + 1) g - w n g ∈ (Ideal.span {ϖ ^ n} • ⊤ : Submodule O ↥LA.T)) → ∃ d ∈ latticeCocycles LA, ∀ n g, ∃ t ∈ (Ideal.span {ϖ ^ n} • ⊤ : Submodule O ↥LA.T), d g = (w n g : A.V) + (t : A.V) := by
  intro l _ K LL _ _ _ O _ _ hG A LA ϖ hϖ hI w hw hstep
  have hcO : IsCompact (Set.range (algebraMap O LL)) := (GlobalTheory.T.coefficient_ring_integers_compact_adic_properties l LL O hG).2.1
  obtain ⟨⟨hD, hDVR, hFr⟩, hfin, hmod, htop, hopen⟩ := hG
  haveI := hD
  haveI := hDVR
  haveI := hFr
  haveI : FiniteDimensional ℚ_[l] LL := hfin
  haveI := hmod
  haveI := htop
  haveI : ContinuousSMul ℚ_[l] LL := IsModuleTopology.toContinuousSMul ℚ_[l] LL
  haveI : ContinuousSMul LL A.V := IsModuleTopology.toContinuousSMul LL A.V
  haveI : IsTopologicalAddGroup A.V := IsModuleTopology.topologicalAddGroup LL A.V
  haveI : T2Space LL := by
    let e := (Module.finBasis ℚ_[l] LL).equivFun
    exact T2Space.of_injective_continuous e.injective (IsModuleTopology.continuous_of_linearMap e.toLinearMap)
  haveI : T2Space A.V := by
    let e := (Module.finBasis LL A.V).equivFun
    exact T2Space.of_injective_continuous e.injective (IsModuleTopology.continuous_of_linearMap e.toLinearMap)

  have hlpr : l.Prime := Fact.out
  let c : ℕ → LL := fun m => algebraMap O LL (((l : ℕ) : O) ^ m)
  have hc : Tendsto c atTop (𝓝 0) := by
    have hcont : Continuous (algebraMap ℚ_[l] LL) := by
      have h : (algebraMap ℚ_[l] LL : ℚ_[l] → LL) = fun a => a • (1 : LL) :=
        funext Algebra.algebraMap_eq_smul_one
      rw [h]
      exact continuous_id.smul continuous_const
    have h1 := (hcont.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := l)))
    rw [map_zero] at h1
    refine h1.congr (fun m => ?_)
    simp [c, Function.comp, map_pow, map_natCast]

  have hl0 : ((l : ℕ) : O) ≠ 0 := by
    intro h
    have h2 := congrArg (algebraMap O LL) h
    rw [map_natCast, map_zero, ← map_natCast (algebraMap ℚ_[l] LL),
      map_eq_zero_iff _ (algebraMap ℚ_[l] LL).injective, Nat.cast_eq_zero] at h2
    exact hlpr.ne_zero h2
  have hlnu : ¬ IsUnit ((l : ℕ) : O) := by
    intro hu
    obtain ⟨a, ha⟩ := hu.exists_right_inv
    have hU : ({1}ᶜ : Set LL) ∈ 𝓝 (0 : LL) := isOpen_compl_singleton.mem_nhds (by simp)
    obtain ⟨m, hm⟩ := (eventually_smul_mem c hc hcO hU).exists
    apply hm (algebraMap O LL (a ^ m)) ⟨_, rfl⟩
    simp only [c, smul_eq_mul, ← map_mul, ← mul_pow, ha, one_pow, map_one, Set.mem_singleton_iff]
  obtain ⟨v, u, hlu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hl0 hϖ

  let Q : ℕ → Submodule O A.V := fun n => ϖ ^ n • LA.T
  have hQT : ∀ n, Q n ≤ LA.T := by
    intro n x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    exact LA.T.smul_mem _ hy
  have hQmono : ∀ m n, m ≤ n → Q n ≤ Q m := by
    intro m n hmn x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨ϖ ^ (n - m) • y, LA.T.smul_mem _ hy, ?_⟩
    rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hmn]
  have hmem : ∀ n (t : ↥LA.T), t ∈ (Ideal.span {ϖ ^ n} • ⊤ : Submodule O ↥LA.T) ↔ (t : A.V) ∈ Q n := by
    intro n t
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists,
      Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨b, -, hb⟩
      exact ⟨b, b.2, by rw [← hb]; rfl⟩
    · rintro ⟨b, hbT, hb⟩
      exact ⟨⟨b, hbT⟩, trivial, Subtype.ext hb⟩
  have hTc : IsCompact (LA.T : Set A.V) := isCompact_of_fg hcO LA.T LA.fg
  have hQc : ∀ n, IsCompact (Q n : Set A.V) := by
    intro n
    have h : (Q n : Set A.V) = (fun x => algebraMap O LL (ϖ ^ n) • x) '' (LA.T : Set A.V) := by
      simp only [Q, Submodule.coe_pointwise_smul, algebraMap_smul]
      rfl
    rw [h]
    exact hTc.image (continuous_const_smul _)
  have hQρ : ∀ n g, ∀ x ∈ Q n, A.ρ g x ∈ Q n := by
    intro n g x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨A.ρ g y, LA.stable g y hy, ?_⟩
    rw [LinearMap.map_smul_of_tower]

  have hshrink : ∀ U ∈ 𝓝 (0 : A.V), ∃ N, ∀ x ∈ Q N, x ∈ U := by
    intro U hU
    obtain ⟨M, hM⟩ := (eventually_smul_mem c hc hTc hU).exists
    refine ⟨v * M, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    have hpow : ϖ ^ (v * M) = ((l : ℕ) : O) ^ M * (↑u⁻¹ : O) ^ M := by
      rw [← mul_pow, hlu, pow_mul, mul_comm (↑u : O), mul_assoc, Units.mul_inv, mul_one]
    have h := hM (((↑u⁻¹ : O) ^ M) • y) (LA.T.smul_mem _ hy)
    rw [hpow, mul_smul]
    simpa only [c, algebraMap_smul] using h
  have hsep : ∀ x : A.V, (∀ n, x ∈ Q n) → x = 0 := by
    intro x hx
    by_contra hne
    obtain ⟨N, hN⟩ := hshrink {x}ᶜ (isOpen_compl_singleton.mem_nhds (Ne.symm hne))
    exact hN x (hx N) rfl

  have hlim : ∀ g, ∃ x : A.V, ∀ n, x - (w n g : A.V) ∈ Q n := by
    intro g
    let C : ℕ → Set A.V := fun n => (fun x => x - (w n g : A.V)) ⁻¹' (Q n : Set A.V)
    have hne := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
      (fun n x hx => by
        have h1 : x - (w (n + 1) g : A.V) ∈ Q n := hQmono n (n + 1) (Nat.le_succ n) hx
        have h2 : ((w (n + 1) g : A.V) - (w n g : A.V)) ∈ Q n := by
          have := (hmem n _).1 (hstep n g)
          simpa using this
        show x - (w n g : A.V) ∈ Q n
        have := (Q n).add_mem h1 h2
        simpa using this)
      (fun n => ⟨w n g, by simp [C]⟩)
      (by
        have : C 0 = (Homeomorph.subRight (w 0 g : A.V)) ⁻¹' (Q 0 : Set A.V) := rfl
        rw [this]
        exact (Homeomorph.subRight (w 0 g : A.V)).isCompact_preimage.2 (hQc 0))
      (fun n => (hQc n).isClosed.preimage (continuous_sub_right _))
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, fun n => Set.mem_iInter.1 hx n⟩
  choose d hd using hlim
  have hdT : ∀ g, d g ∈ LA.T := by
    intro g
    have := LA.T.add_mem (hQT 0 (hd g 0)) (w 0 g).2
    simpa using this

  have hcocn : ∀ n g h, (w n (g * h) : A.V) - w n g - A.ρ g (w n h) ∈ Q n := by
    intro n g h
    have h1 := (hw n).2 g h
    simp only [actQ, Submodule.mapQ_apply] at h1
    rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq] at h1
    have := (hmem n _).1 h1
    simp only [Submodule.coe_sub, Submodule.coe_add] at this
    rw [sub_sub]
    exact this
  have hcoc : ∀ g h, d (g * h) = d g + A.ρ g (d h) := by
    intro g h
    have : d (g * h) - d g - A.ρ g (d h) = 0 := by
      refine hsep _ (fun n => ?_)
      have e : d (g * h) - d g - A.ρ g (d h) = (d (g * h) - w n (g * h)) - (d g - w n g)
          - A.ρ g (d h - w n h) + ((w n (g * h) : A.V) - w n g - A.ρ g (w n h)) := by
        rw [map_sub]; abel
      rw [e]
      exact (Q n).add_mem ((Q n).sub_mem ((Q n).sub_mem (hd _ n) (hd g n)) (hQρ n g _ (hd h n)))
        (hcocn n g h)
    exact sub_eq_zero.1 (by rw [← sub_sub]; exact this)

  have hcont : Continuous d := by
    rw [continuous_iff_continuousAt]
    intro g₀
    rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
    intro U hU
    obtain ⟨N, hN⟩ := hshrink U hU
    have hlc := (IsLocallyConstant.iff_eventually_eq _).1 (hw N).1 g₀
    refine Filter.mem_map.2 ?_
    filter_upwards [hlc] with g hg
    show d g - d g₀ ∈ U
    apply hN
    rw [Submodule.Quotient.eq] at hg
    have h3 := (hmem N _).1 hg
    simp only [Submodule.coe_sub] at h3
    have e : d g - d g₀ = (d g - w N g) - (d g₀ - w N g₀) + ((w N g : A.V) - w N g₀) := by abel
    rw [e]
    exact (Q N).add_mem ((Q N).sub_mem (hd g N) (hd g₀ N)) h3
  refine ⟨d, ⟨⟨hcont, hcoc⟩, fun g _ => hdT g⟩, fun n g => ?_⟩
  refine ⟨⟨d g - w n g, hQT n (hd g n)⟩, (hmem n _).2 (hd g n), ?_⟩
  simp
end GlobalTheory.LimCocycle

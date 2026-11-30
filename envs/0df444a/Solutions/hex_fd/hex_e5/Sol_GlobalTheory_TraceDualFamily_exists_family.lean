-- Prove2me | solution 1 for GlobalTheory.TraceDualFamily.exists_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:47:23.050637+00:00
-- url     : https://prove2.me/submissions/c0633b67-9ceb-4c67-966a-65191b55b76c

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_8d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceDualFamilyInverseHalfDifferent
import Theorems.hex_84.hex_10.Thm_GlobalTheory_TraceDualFamily_conj_conj
import Theorems.hex_e8.hex_73.Thm_GlobalTheory_TraceDualFamily_mem_range_iff
import Theorems.hex_0d.hex_2a.Thm_GlobalTheory_TraceDualFamily_isIntegral_trace_conj
import Theorems.hex_38.hex_ee.Thm_GlobalTheory_TraceDualFamily_isLocalizedModule_subtype
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory
open GlobalTheory.TraceDualFamily
open scoped nonZeroDivisors
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
namespace GlobalTheory.TraceDualFamily
theorem _root_.solution (c : E ≃ₐ[ℚ] E) (φ₀ : E →+* ℂ)
    (hc : ∀ (φ : E →+* ℂ) (x : E), φ (c x) = starRingEnd ℂ (φ x))
    (I : FractionalIdeal (𝓞 E)⁰ E)
    (hI : ∀ x : E, x ∈ I ↔ ∀ y ∈ I, Algebra.trace K E (x * c y) ∈ (algebraMap (𝓞 K) K).range) :
    ∃ (r : ℕ) (a a' : Fin r → E), (∀ k, a k ∈ I) ∧ (∀ k, a' k ∈ I) ∧
      ∀ t : E, t = ∑ k, (Algebra.trace K E (t * c (a' k))) • a k := by
  have hI0 : I ≠ 0 := by
    rintro rfl
    have := (hI 1).mpr (by
      intro y hy
      rw [FractionalIdeal.mem_zero_iff] at hy
      subst hy
      simp)
    rw [FractionalIdeal.mem_zero_iff] at this
    exact one_ne_zero this
  let Λ : Submodule (𝓞 K) E := (I : Submodule (𝓞 E) E).restrictScalars (𝓞 K)
  have hsp : Submodule.span K (Λ : Set E) = ⊤ := by
    obtain ⟨x, hx, hx0⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger hI0
    rw [eq_top_iff]
    intro t _
    have hx' : algebraMap (𝓞 E) E x ≠ 0 := by simpa using hx
    have halg : IsAlgebraic ℤ (t / algebraMap (𝓞 E) E x) :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr (Algebra.IsAlgebraic.isAlgebraic _)
    obtain ⟨n, hn0, hn⟩ := halg.exists_integral_multiple
    have hmem : (n : E) * t ∈ Λ := by
      have := (I : Submodule (𝓞 E) E).smul_mem (⟨_, hn⟩ : 𝓞 E) hx0
      convert this using 1
      change _ ↔ (n • (t / algebraMap (𝓞 E) E x)) * algebraMap (𝓞 E) E x ∈ _
      rw [zsmul_eq_mul, mul_assoc, div_mul_cancel₀ _ hx']
      rfl
    have hnK : (n : K) ≠ 0 := by exact_mod_cast hn0
    have : t = (n : K)⁻¹ • ((n : E) * t) := by
      have hnE : (n : E) ≠ 0 := by exact_mod_cast hn0
      rw [Algebra.smul_def, map_inv₀, map_intCast, inv_mul_cancel_left₀ hnE]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)
  have : Module.Finite (𝓞 K) Λ := Module.Finite.iff_fg.mpr
    (Submodule.FG.restrictScalars (FractionalIdeal.fg_of_isNoetherianRing le_rfl I))
  have : Module.FinitePresentation (𝓞 K) Λ := Module.finitePresentation_of_finite _ _
  have : Module.Projective (𝓞 K) Λ := Module.Flat.projective_of_finitePresentation
  obtain ⟨m, f, g, -, -, hfg'⟩ := Module.Finite.exists_comp_eq_id_of_projective (𝓞 K) Λ
  have := isLocalizedModule_subtype Λ hsp
  have hext : ∀ i : Fin m, ∃ w : E, ∀ y : Λ, Algebra.trace K E ((y : E) * c w) = (g y i : K) := by
    intro i
    let φ : Λ →ₗ[𝓞 K] K := Algebra.linearMap (𝓞 K) K ∘ₗ LinearMap.proj i ∘ₗ g
    let ψ : E →ₗ[𝓞 K] K := IsLocalizedModule.lift (𝓞 K)⁰ Λ.subtype φ
      (IsLocalizedModule.map_units (S := (𝓞 K)⁰) (Algebra.linearMap (𝓞 K) K))
    obtain ⟨u, hu⟩ := ((Algebra.traceForm K E).toDual (traceForm_nondegenerate K E)).surjective
      (ψ.extendScalarsOfIsLocalization (𝓞 K)⁰ K)
    refine ⟨c.symm u, fun y => ?_⟩
    have h1 := LinearMap.congr_fun hu (y : E)
    rw [LinearMap.BilinForm.toDual_def, Algebra.traceForm_apply] at h1
    rw [AlgEquiv.apply_symm_apply, mul_comm, h1]
    exact IsLocalizedModule.lift_apply (𝓞 K)⁰ Λ.subtype φ
      (IsLocalizedModule.map_units (S := (𝓞 K)⁰) (Algebra.linearMap (𝓞 K) K)) y
  choose w hw using hext
  refine ⟨m, fun i => (f (Pi.single i 1) : E), w, fun i => Subtype.prop (f (Pi.single i 1)),
    fun i => ?_, ?_⟩
  · refine (hI _).mpr fun y hy => (mem_range_iff _).mpr ?_
    have e : w i * c y = c (y * c (w i)) := by rw [map_mul, conj_conj c φ₀ hc, mul_comm]
    rw [e]
    refine isIntegral_trace_conj c φ₀ hc _ ?_
    rw [hw i ⟨y, hy⟩]
    exact RingOfIntegers.isIntegral_coe _
  · intro u
    have hu : u ∈ Submodule.span K (Λ : Set E) := hsp ▸ Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem y hy =>
      have h1 : f (g ⟨y, hy⟩) = ⟨y, hy⟩ := LinearMap.congr_fun hfg' _
      have h2 : g ⟨y, hy⟩ = ∑ i, g ⟨y, hy⟩ i • (Pi.single i 1 : Fin m → 𝓞 K) := by
        ext j; simp [Pi.single_apply]
      rw [h2, map_sum] at h1
      have h3 := congrArg Subtype.val h1
      simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul] at h3
      refine h3.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [hw i ⟨y, hy⟩]
      exact (algebraMap_smul K _ _).symm
    | zero => simp
    | add x y _ _ hx hy =>
      conv_lhs => rw [hx, hy]
      simp [add_mul, Finset.sum_add_distrib, add_smul]
    | smul a x _ hx =>
      conv_lhs => rw [hx]
      simp [Finset.smul_sum, mul_smul]
end GlobalTheory.TraceDualFamily

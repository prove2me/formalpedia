-- Prove2me | solution 1 for MassDataMassesW.Abs.unfold_mass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:18:17.911132+00:00
-- url     : https://prove2.me/submissions/5de8ce37-e0c4-4145-a1b2-777d1fc9730a

import Mathlib
import Definitions.hex_e8.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_UnfoldAbs
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_b7.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_UnfAbs
import Theorems.hex_13.hex_e2.Thm_MassDataMassesW_Abs_meas_eq_lint_cnt
import Theorems.hex_73.hex_52.Thm_MassDataMassesW_Abs_meas_smul_set
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
open MeasureTheory Set
open scoped ENNReal Pointwise
open MassDataMassesW MassDataMassesW.Abs
variable {G Gf : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
  [Group Gf] [MeasurableSpace Gf] [MeasurableMul Gf]
namespace MassDataMassesW.Abs
theorem _root_.solution {Γ : Subgroup G} [Countable Γ] {μ : Measure G} [μ.IsMulLeftInvariant]
    {𝓕 : Set G} (h𝓕 : IsFundamentalDomain Γ 𝓕 μ)
    (p : G →* Gf) (hp : Measurable p) (Γf U : Subgroup Gf)
    (himg : Γ.map p = Γf) (hinj : ∀ γ ∈ Γ, p γ = 1 → γ = 1)
    (hU : MeasurableSet (U : Set Gf)) (hfin : Formalism.L2.SG.TypedSets.MassFinite Γf U)
    (c0 : ℝ≥0∞) (hc0 : ∀ x : Gf, μ (p ⁻¹' (x • (U : Set Gf))) = c0) :
    μ 𝓕 = c0 * ENNReal.ofReal (Formalism.L2.SG.TypedSets.massCl Γf U) := by
  classical
  obtain ⟨hC, hS⟩ := hfin
  haveI := Fintype.ofFinite (DoubleCoset.Quotient (Γf : Set Gf) (U : Set Gf))

  haveI : Countable Γf := by
    have hsurj : Function.Surjective (fun γ : Γ => (⟨p γ, himg ▸ Subgroup.mem_map_of_mem p γ.2⟩ : Γf)) := by
      rintro ⟨y, hy⟩
      rw [← himg] at hy
      obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.1 hy
      exact ⟨⟨γ, hγ⟩, rfl⟩
    exact hsurj.countable
  let cl : Gf → DoubleCoset.Quotient (Γf : Set Gf) (U : Set Gf) := DoubleCoset.mk Γf U
  let xo : DoubleCoset.Quotient (Γf : Set Gf) (U : Set Gf) → Gf := fun c => Quotient.out c
  let Nc : DoubleCoset.Quotient (Γf : Set Gf) (U : Set Gf) → ℕ := fun c =>
    Nat.card ↥(Γf ⊓ U.map (MulAut.conj (xo c)).toMonoidHom)

  have hcl : ∀ c, cl ⁻¹' {c} = ⋃ δ : Γf, (δ : Gf) • (xo c • (U : Set Gf)) := by
    intro c
    ext y
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion]
    constructor
    · intro hy
      have h1 := (DoubleCoset.eq Γf U (xo c) y).1 (by
        show DoubleCoset.mk Γf U (Quotient.out c) = DoubleCoset.mk Γf U y
        rw [DoubleCoset.out_eq']; exact hy.symm)
      obtain ⟨h, hh, k, hk, rfl⟩ := h1
      refine ⟨⟨h, hh⟩, ?_⟩
      rw [smul_smul]
      exact ⟨k, hk, by simp [smul_eq_mul]⟩
    · rintro ⟨δ, k, hk, hy⟩
      obtain ⟨k', hk', rfl⟩ := hk
      simp only [smul_eq_mul] at hy
      show DoubleCoset.mk Γf U y = c
      rw [← DoubleCoset.out_eq' Γf U c, DoubleCoset.eq]
      exact ⟨δ⁻¹, Γf.inv_mem δ.2, k'⁻¹, U.inv_mem hk', by rw [← hy]; simp [xo, mul_assoc]⟩
  have hDm : ∀ c, MeasurableSet (cl ⁻¹' {c}) := by
    intro c
    rw [hcl c]
    exact MeasurableSet.iUnion fun δ => meas_smul_set (meas_smul_set hU _) _

  have hcnt : ∀ c g, PI.VolStabSW.cntN Γ (p ⁻¹' (xo c • (U : Set Gf))) g =
      (cl ⁻¹' {c}).indicator (fun _ => (Nc c : ℝ≥0∞)) (p g) := by
    intro c g
    unfold PI.VolStabSW.cntN
    by_cases hg : cl (p g) = c
    · rw [indicator_of_mem (show p g ∈ cl ⁻¹' {c} from hg)]
      have h1 := (DoubleCoset.eq Γf U (xo c) (p g)).1 (by
        show DoubleCoset.mk Γf U (Quotient.out c) = DoubleCoset.mk Γf U (p g)
        rw [DoubleCoset.out_eq']; exact hg.symm)
      obtain ⟨h, hh, k, hk, hpg⟩ := h1
      rw [← himg] at hh
      obtain ⟨γ0, hγ0, rfl⟩ := Subgroup.mem_map.1 hh
      let V : Subgroup Gf := U.map (MulAut.conj (xo c)).toMonoidHom
      have hiff : ∀ γ : Γ, ((γ : G) * g ∈ p ⁻¹' (xo c • (U : Set Gf))) ↔ p ((γ : G) * γ0) ∈ V := by
        intro γ
        simp only [mem_preimage, map_mul, hpg]
        rw [mem_smul_set_iff_inv_smul_mem, smul_eq_mul]
        simp only [V, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, SetLike.mem_coe]
        constructor
        · intro hm
          refine ⟨(xo c)⁻¹ * (p γ * p γ0) * xo c, ?_, by group⟩
          have := U.mul_mem hm (U.inv_mem hk)
          convert this using 1
          group
        · rintro ⟨v, hv, hv'⟩
          have e : (xo c)⁻¹ * (p γ * (p γ0 * xo c * k)) = v * k := by
            calc _ = (xo c)⁻¹ * ((p γ * p γ0) * xo c * k) := by group
              _ = (xo c)⁻¹ * ((xo c * v * (xo c)⁻¹) * xo c * k) := by rw [hv']
              _ = v * k := by group
          rw [e]
          exact U.mul_mem hv hk
      have hsum1 : ∑' γ : Γ, (p ⁻¹' (xo c • (U : Set Gf))).indicator (fun _ => (1 : ℝ≥0∞)) ((γ : G) * g) =
          ∑' γ : Γ, {γ : Γ | p (γ : G) ∈ V}.indicator (fun _ => (1 : ℝ≥0∞)) (γ * ⟨γ0, hγ0⟩) := by
        refine tsum_congr fun γ => ?_
        by_cases hm : (γ : G) * g ∈ p ⁻¹' (xo c • (U : Set Gf))
        · rw [indicator_of_mem hm, indicator_of_mem]
          exact (hiff γ).1 hm
        · rw [indicator_of_notMem hm, indicator_of_notMem]
          exact fun h' => hm ((hiff γ).2 h')
      have hsh : ∑' γ : Γ, {γ : Γ | p (γ : G) ∈ V}.indicator (fun _ => (1 : ℝ≥0∞)) (γ * ⟨γ0, hγ0⟩) =
          ∑' γ : Γ, {γ : Γ | p (γ : G) ∈ V}.indicator (fun _ => (1 : ℝ≥0∞)) γ :=
        (Equiv.mulRight (⟨γ0, hγ0⟩ : Γ)).tsum_eq
          (fun γ => {γ : Γ | p (γ : G) ∈ V}.indicator (fun _ => (1 : ℝ≥0∞)) γ)
      rw [hsum1, hsh]
      rw [← tsum_subtype, ENNReal.tsum_one]
      let φ : {γ : Γ | p (γ : G) ∈ V} → ↥(Γf ⊓ V) := fun t =>
        ⟨p ((t : Γ) : G), Subgroup.mem_inf.2 ⟨by rw [← himg]; exact Subgroup.mem_map_of_mem p (t : Γ).2, t.2⟩⟩
      have hφi : Function.Injective φ := by
        intro t t' htt
        have e1 : p ((t : Γ) : G) = p ((t' : Γ) : G) := congrArg Subtype.val htt
        have e2 : ((t : Γ) : G)⁻¹ * ((t' : Γ) : G) = 1 := by
          apply hinj _ (Γ.mul_mem (Γ.inv_mem (t : Γ).2) (t' : Γ).2)
          rw [map_mul, map_inv, e1, inv_mul_cancel]
        exact Subtype.ext (Subtype.ext (inv_mul_eq_one.1 e2))
      have hφs : Function.Surjective φ := by
        rintro ⟨y, hy⟩
        obtain ⟨hy1, hy2⟩ := Subgroup.mem_inf.1 hy
        rw [← himg] at hy1
        obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.1 hy1
        exact ⟨⟨⟨γ, hγ⟩, hy2⟩, rfl⟩
      haveI : Finite ↥(Γf ⊓ V) := hS (xo c)
      haveI : Finite {γ : Γ | p (γ : G) ∈ V} := Finite.of_injective φ hφi
      have hT : Nat.card {γ : Γ | p (γ : G) ∈ V} = Nc c :=
        Nat.card_congr (Equiv.ofBijective φ ⟨hφi, hφs⟩)
      rw [ENat.card_eq_coe_natCard, hT]
      simp
    · rw [indicator_of_notMem (show p g ∉ cl ⁻¹' {c} from hg)]
      refine ENNReal.tsum_eq_zero.2 fun γ => indicator_of_notMem (fun hm => hg ?_) _
      rw [mem_preimage, mem_smul_set] at hm
      obtain ⟨k, hk, hk'⟩ := hm
      show DoubleCoset.mk Γf U (p g) = c
      rw [← DoubleCoset.out_eq' Γf U c, DoubleCoset.eq]
      refine ⟨p γ, by rw [← himg]; exact Subgroup.mem_map_of_mem p γ.2, k⁻¹, U.inv_mem hk, ?_⟩
      rw [map_mul, smul_eq_mul] at hk'
      rw [← hk']
      simp [xo]

  have hpiece : ∀ c, (Nc c : ℝ≥0∞) * μ (𝓕 ∩ p ⁻¹' (cl ⁻¹' {c})) = c0 := by
    intro c
    rw [← hc0 (xo c), meas_eq_lint_cnt h𝓕 (hp (meas_smul_set hU _))]
    simp_rw [hcnt c]
    have : (fun g => (cl ⁻¹' {c}).indicator (fun _ => (Nc c : ℝ≥0∞)) (p g)) =
        (p ⁻¹' (cl ⁻¹' {c})).indicator (fun _ => (Nc c : ℝ≥0∞)) := by
      ext g; simp [indicator]
    rw [this, lintegral_indicator_const (hp (hDm c)), Measure.restrict_apply (hp (hDm c)), inter_comm]
  have hNpos : ∀ c, 0 < Nc c := by
    intro c
    haveI := hS (xo c)
    haveI : Nonempty ↥(Γf ⊓ U.map (MulAut.conj (xo c)).toMonoidHom) := ⟨1⟩
    exact Nat.card_pos

  have hsum : μ 𝓕 = ∑ c, μ (𝓕 ∩ p ⁻¹' (cl ⁻¹' {c})) := by
    have e1 : μ 𝓕 = μ.restrict 𝓕 univ := by rw [Measure.restrict_apply_univ]
    have e2 : (univ : Set G) = ⋃ c ∈ (Finset.univ : Finset (DoubleCoset.Quotient (Γf : Set Gf) (U : Set Gf))),
        p ⁻¹' (cl ⁻¹' {c}) := by
      ext g; simp
    rw [e1, e2, measure_biUnion_finset]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Measure.restrict_apply (hp (hDm c)), inter_comm]
    · intro c _ c' _ hne
      exact Set.disjoint_left.2 fun g h1 h2 => hne (h1.symm.trans h2)
    · intro c _
      exact hp (hDm c)
  rw [hsum]
  have hm : Formalism.L2.SG.TypedSets.massCl Γf U = ∑ c, ((Nc c : ℕ) : ℝ)⁻¹ := by
    unfold Formalism.L2.SG.TypedSets.massCl
    rw [finsum_eq_sum_of_fintype]
  rw [hm, ENNReal.ofReal_sum_of_nonneg (fun c _ => by positivity), Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hN0 : (Nc c : ℝ≥0∞) ≠ 0 := by exact_mod_cast (hNpos c).ne'
  rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hNpos c), ENNReal.ofReal_natCast, ← div_eq_mul_inv,
    ENNReal.eq_div_iff hN0 (ENNReal.natCast_ne_top _)]
  exact hpiece c
end MassDataMassesW.Abs

-- Prove2me | solution 1 for GlobalTheory.CM.TensorDeg.exists_eigenline
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:38:19.93995+00:00
-- url     : https://prove2.me/submissions/3ffc1982-3a2c-4c83-975f-d927cc2d639d

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_fc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegralTangentVectorCoordinates
import Definitions.hex_1a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SingleMemSpanIffOfSelfDual
import Definitions.hex_91.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueExtendRingOfIntegersHom
import Definitions.hex_7d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveLieCharacterOfAdjoinGenerator
import Definitions.hex_a8.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HermFormSumSum
import Definitions.hex_1c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieTensorLine
import Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegersOfCmFieldConjStructure
import Definitions.hex_f7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLieRepresentationEigenLatticesStatement
import Definitions.hex_a8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueCmHermitianLatticeFormStatement
import Definitions.hex_c6.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TwoMulDegDualLineCmIdealStatement
import Definitions.hex_f5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieAlgebraSquaredLengthCompPairingHomStatement
import Definitions.hex_5e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFractionalIdealTraceFormRankOneStatement
import Definitions.hex_a3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TwoMulDegreeEigenLatticeTensorRankOne
import Theorems.hex_42.hex_7b.Thm_GlobalTheory_CM_TensorDeg_eq_zero_of_re_diag
import Theorems.hex_28.hex_76.Thm_GlobalTheory_CM_TensorDeg_span_embeddings_eq_top
import Theorems.hex_95.hex_8d.Thm_GlobalTheory_CM_TensorDeg_form_eq_of_span
import Theorems.hex_d3.hex_81.Thm_GlobalTheory_CM_single_mem_span_iff_of_selfDual
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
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



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.TensorDeg
namespace GlobalTheory.CM.TensorDeg
theorem _root_.solution {E K O L V I : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    [CommRing O] [AddCommGroup L] [Module (𝓞 E) L] [Module O L] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
    [IsScalarTower (𝓞 K) K V] [Fintype I] (σ : I → (E →+* K)) (hσ : Function.Injective σ) (i₀ : I)
    (τ₀ : O →+* 𝓞 K) (w : O) (hw : ∀ s : K →+* ℂ, (s (τ₀ w)).im ≠ 0) (e : L →ₗ[𝓞 E] E)
    (he : ∀ i (k : O) a, σ i (e (k • a)) = τ₀ k * σ i (e a)) (a₀ : L) (h₀ : e a₀ ≠ 0) (β : E)
    (hβ : ∀ s : E →+* ℂ, 0 < (s β).re ∧ (s β).im = 0) (hK : L → L → O)
    (hh : ∀ a b, (τ₀ (hK a b) : K) = ∑ i, σ i (β * e a * IsCMField.complexConj E (e b)))
    (N : ℕ) (x y : Fin N → L) (hdual : ∀ a, a = ∑ m, hK a (y m) • x m) (h : HermFam K V) (n : (K →+* ℂ) → ℝ)
    (hn : ∀ s, 0 < n s) (c : L →+ V) (hc : ∀ (k : O) a, c (k • a) = (τ₀ k : K) • c a) (r : 𝓞 E → V →ₗ[K] V)
    (hr : ∀ s a, c (s • a) = r s (c a))
    (hnorm : ∀ s a, (h.form s (c a) (c a)).re = (s (τ₀ (hK a a))).re * n s) :
    ∃ v : V, v ≠ 0 ∧ (∀ s, (h.form s v v).re = (s (σ i₀ β)).re * n s) ∧
      ∀ z, (z ∈ Submodule.span (𝓞 K) (Set.range c) ∧ ∀ a : 𝓞 E, r a z = σ i₀ a • z) ↔
        ∃ t : K, z = t • v ∧ ∀ b, IsIntegral ℤ (t * σ i₀ (β * IsCMField.complexConj E (e b))) := by
  classical
  set ev : L → I → K := fun a i => σ i (e a) with hev
  set dv : L → I → K := fun b i => σ i (β * IsCMField.complexConj E (e b)) with hdv
  have hsp : Submodule.span K (Set.range ev) = ⊤ := span_embeddings_eq_top σ hσ e a₀ h₀
  have hh' : ∀ a b, algebraMap (𝓞 K) K (τ₀ (hK a b)) = ∑ i, ev a i * dv b i := fun a b =>
    (hh a b).trans (Finset.sum_congr rfl fun i _ => by simp only [hev, hdv, map_mul]; ring)
  have hexp : ∀ a, ev a = ∑ m, algebraMap (𝓞 K) K (τ₀ (hK a (y m))) • ev (x m) := fun a => by
    funext i
    conv_lhs => rw [hdual a]
    simp only [hev, map_sum, he, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  let Φ : (I → K) →ₗ[K] V :=
    { toFun := fun z => ∑ m, (∑ i, z i * dv (y m) i) • c (x m)
      map_add' := fun z z' => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, add_smul]
      map_smul' := fun t z => by
        simp only [Pi.smul_apply, smul_eq_mul, _root_.mul_assoc, ← Finset.mul_sum, mul_smul, Finset.smul_sum,
          RingHom.id_apply] }
  have hΦ : ∀ a, Φ (ev a) = c a := fun a => by
    conv_rhs => rw [hdual a]
    simp only [map_sum, hc]
    change ∑ m, (∑ i, ev a i * dv (y m) i) • c (x m) = _
    simp only [← hh']
  let b : (K →+* ℂ) → I → ℝ := fun s i => (s (σ i β)).re * n s
  have hb : ∀ s i, 0 < b s i := fun s i => mul_pos (hβ (s.comp (σ i))).1 (hn s)
  have hb' : ∀ (s : K →+* ℂ) i, (b s i : ℂ) = s (σ i β) * n s := fun s i => by
    have : s (σ i β) = ((s (σ i β)).re : ℂ) := Complex.ext rfl (hβ (s.comp (σ i))).2
    rw [this]
    simp [b]
  have hform : ∀ s z z', h.form s (Φ z) (Φ z') = ∑ i, b s i * (starRingEnd ℂ (s (z i)) * s (z' i)) := fun s => by
    refine form_eq_of_span h s Φ ev (b s) hsp fun a a' => sub_eq_zero.1 ?_
    refine eq_zero_of_re_diag (fun a a' => h.form s (Φ (ev a)) (Φ (ev a')) -
      ∑ i, b s i * (starRingEnd ℂ (s (ev a i)) * s (ev a' i))) (fun a => w • a) (s (τ₀ w)) (hw s)
      (fun a a' a'' => ?_) (fun a a' => ?_) (fun a a' => ?_) (fun a => ?_) a a'
    · simp only [hΦ]
      simp only [map_add, h.add_right, hev, mul_add, Finset.sum_add_distrib]
      ring
    · rw [map_sub, h.conj_symm, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by simp [_root_.mul_comm]
    · simp only [hΦ]
      simp only [hc, h.smul_right, hev, he, mul_sub, Finset.mul_sum, map_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · have : ∑ i, b s i * (starRingEnd ℂ (s (ev a i)) * s (ev a i)) = s (τ₀ (hK a a)) * n s := by
        rw [hh, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := IsCMField.complexEmbedding_complexConj E (s.comp (σ i)) (e a)
        simp only [RingHom.comp_apply] at this
        rw [hb', map_mul, map_mul, map_mul, map_mul, this]
        simp only [hev]
        ring
      rw [this, hΦ, Complex.sub_re, hnorm, Complex.re_mul_ofReal, sub_self]
  obtain ⟨s₀⟩ : Nonempty (K →+* ℂ) := inferInstance
  have hinj : ∀ z, Φ z = 0 → z = 0 := fun z hz => by
    have h1 := hform s₀ z z
    have h2 : h.form s₀ 0 0 = 0 := by simpa using h.smul_right s₀ 0 0 0
    rw [hz, h2] at h1
    have h3 : ∑ i, b s₀ i * Complex.normSq (s₀ (z i)) = 0 := by
      have : ((∑ i, b s₀ i * Complex.normSq (s₀ (z i)) : ℝ) : ℂ) = 0 := by
        rw [h1]
        push_cast
        exact Finset.sum_congr rfl fun i _ => by rw [Complex.normSq_eq_conj_mul_self]
      exact_mod_cast this
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hb s₀ i).le (Complex.normSq_nonneg _)] at h3
    funext i
    have := (mul_eq_zero.1 (h3 i (Finset.mem_univ i))).resolve_left (hb s₀ i).ne'
    simpa using this
  have hinj' : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 hinj
  have hact : ∀ (a : 𝓞 E) z, r a (Φ z) = Φ fun i => σ i a * z i := fun a z => by
    have hz : z ∈ Submodule.span K (Set.range ev) := hsp ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨u, rfl⟩ := hv
      rw [hΦ, ← hr, ← hΦ]
      congr 1
      funext i
      simp [hev, Algebra.smul_def]
    | zero => simp only [Pi.zero_apply, mul_zero, map_zero]; exact (map_zero Φ).symm
    | add u v _ _ hu hv =>
      rw [map_add, map_add, hu, hv, ← map_add]
      congr 1
      funext i
      simp [mul_add]
    | smul t u _ hu =>
      rw [map_smul, map_smul, hu, ← map_smul]
      congr 1
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  have hmap : Submodule.span (𝓞 K) (Set.range c) =
      (Submodule.span (𝓞 K) (Set.range ev)).map (Φ.restrictScalars (𝓞 K)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 2
    exact funext fun a => (hΦ a).symm
  have hline := single_mem_span_iff_of_selfDual O (𝓞 K) K L I τ₀ hK ev dv N x y hh' hexp hsp i₀
  have hint : ∀ t : K, t ∈ (algebraMap (𝓞 K) K).range ↔ IsIntegral ℤ t := fun t =>
    ⟨fun ⟨u, hu⟩ => hu ▸ u.isIntegral_coe, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩
  have hsing : ∀ t : K, t • Φ (Pi.single i₀ 1) = Φ (Pi.single i₀ t) := fun t => by
    rw [← map_smul, ← Pi.single_smul, smul_eq_mul, _root_.mul_one]
  refine ⟨Φ (Pi.single i₀ 1), fun hv => ?_, fun s => ?_, fun z => ⟨?_, ?_⟩⟩
  · simpa using congrFun (hinj _ hv) i₀
  · rw [hform, Finset.sum_eq_single i₀ (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp)]
    simp [b]
  · rintro ⟨hz, hz'⟩
    rw [hmap] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    have hu' : u = Pi.single i₀ (u i₀) := by
      funext i
      by_cases hi : i = i₀
      · simp [hi]
      · rw [Pi.single_eq_of_ne hi]
        by_contra hne
        refine hi (hσ (IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 E)) (RingHom.ext fun a => ?_)))
        have := hz' a
        rw [LinearMap.restrictScalars_apply, hact, ← map_smul] at this
        exact mul_right_cancel₀ hne (congrFun (hinj' this) i)
    refine ⟨u i₀, by rw [hsing, ← hu']; rfl, fun a => (hint _).1 ((hline (u i₀)).1 (hu' ▸ hu) a)⟩
  · rintro ⟨t, rfl, ht⟩
    rw [hsing, hmap]
    refine ⟨⟨_, (hline t).2 fun a => (hint _).2 (ht a), rfl⟩, fun a => ?_⟩
    rw [hact, ← map_smul]
    congr 1
    funext i
    by_cases hi : i = i₀
    · simp [hi]
    · simp [Pi.single_eq_of_ne hi]
end GlobalTheory.CM.TensorDeg

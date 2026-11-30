-- Prove2me | solution 1 for GlobalTheory.exists_short_basis_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:04:15.25719+00:00
-- url     : https://prove2.me/submissions/87d9b439-3d46-4689-87fd-5f814c47c225

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_a4.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantOperators
import Definitions.hex_68.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_QuadraticCoefficientForms
import Definitions.hex_1a.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianTraceFormVanishing
import Definitions.hex_9a.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_DiscriminantEstimates_DiscriminantTheorems_ScaledBoundInequality
import Definitions.hex_bd.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MinimumGrowthBounds
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_TraceHermNondegenerate
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HyperbolicFlagDataBasePoint
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
import Theorems.hex_42.hex_84.Thm_GlobalTheory_ThickPoint_exists_euclidean_real
import Theorems.hex_30.hex_a3.Thm_GlobalTheory_ThickPoint_transference_pair
import Theorems.hex_a2.hex_38.Thm_GlobalTheory_ThickPoint_traceFormOf_apply
import Theorems.hex_24.hex_81.Thm_GlobalTheory_ThickPoint_traceFormOf_isSymm
import Theorems.hex_ff.hex_84.Thm_GlobalTheory_ThickPoint_traceFormOf_nondegenerate
import Theorems.hex_14.hex_da.Thm_GlobalTheory_ThickPoint_majForm_apply
import Theorems.hex_5d.hex_42.Thm_GlobalTheory_ThickPoint_pair_eq
import Theorems.hex_24.hex_92.Thm_GlobalTheory_DualFamily_isIntegral_cc
import Theorems.hex_f4.hex_b1.Thm_GlobalTheory_ShortVectors_exists_basis
import Theorems.hex_e4.hex_7a.Thm_GlobalTheory_ShortVectors_finrank_eq
import Theorems.hex_ad.hex_b4.Thm_GlobalTheory_TraceDualMin_cc_cc
import Theorems.hex_6b.hex_01.Thm_GlobalTheory_TraceDualMin_herm_smul_left
import Theorems.hex_e8.hex_ee.Thm_GlobalTheory_TraceDualMin_herm_smul_right
import Theorems.hex_0a.hex_0e.Thm_GlobalTheory_TraceDualMin_isIntegral_cc
import Theorems.hex_fd.hex_1e.Thm_GlobalTheory_TraceDualMin_mem_inv_different
import Theorems.hex_c0.hex_78.Thm_GlobalTheory_coe_different_ne_zero
import Theorems.hex_1f.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_hermC_jp_jp
import Theorems.hex_f8.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowMajorantFlags_maj_smul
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
import Theorems.hex_d9.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_smul_left
import Theorems.hex_27.hex_7d.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_smul_right
import Theorems.hex_1f.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_FD_IntegralTraceNormBounds_cc_cc
import Theorems.hex_4a.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantConjugateTransfer_maj_nonneg
import Theorems.hex_58.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_gI_comm
import Theorems.hex_aa.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_gI_self
import Theorems.hex_25.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_gI_smul_left
import Theorems.hex_65.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_maj_nonneg
import Theorems.hex_21.hex_38.Thm_ReciprocityTheory_ChartRestriction_G_FD_QuadraticCoefficientForms_card_Psi
import Theorems.hex_92.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_FD_UnipotentCoefficientShift_maj_smul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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


section
open NumberField ReciprocityTheory.ChartRestriction.G.FD Module Submodule
open scoped nonZeroDivisors
namespace GlobalTheory
namespace ThickPoint
section Abstract
variable {W : Type} [AddCommGroup W] [Module ℝ W]
variable {V : Type} [AddCommGroup V] [Module ℚ V]
end Abstract
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
end ThickPoint
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open NumberField Module Submodule in
open scoped nonZeroDivisors in
variable {E : Type} [Field E] [NumberField E] [IsCMField E] in
private lemma isIntegral_natAbs_discr_mul_of_mem_inv_differentIdeal {z : E}
    (hz : z ∈ (↑(differentIdeal ℤ (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E)⁻¹) :
    IsIntegral ℤ (((discr E).natAbs : E) * z) := by
  have hD : (((discr E).natAbs : 𝓞 E)) ∈ differentIdeal ℤ (𝓞 E) := by
    have h := Ideal.absNorm_mem (differentIdeal ℤ (𝓞 E))
    rwa [absNorm_differentIdeal E (𝓞 E)] at h
  have hD' : ((discr E).natAbs : E) ∈
      (↑(differentIdeal ℤ (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E) :=
    (FractionalIdeal.mem_coeIdeal _).mpr ⟨_, hD, by simp⟩
  have hmul := FractionalIdeal.mul_mem_mul hD' hz
  rw [mul_inv_cancel₀ _root_.GlobalTheory.coe_different_ne_zero, FractionalIdeal.mem_one_iff] at hmul
  obtain ⟨a, ha⟩ := hmul
  rw [← ha]
  exact RingOfIntegers.isIntegral_coe a
end GlobalTheory
end

set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD Module Submodule
open scoped nonZeroDivisors
open GlobalTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open NumberField Module Submodule
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory
namespace _root_.GlobalTheory
theorem _root_.solution {r : ℕ} (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.DataX E r) (x : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r)
    (hx : x ∈ X.dom) (ε : ℝ) (hε : 0 < ε)
    (hmin : ∀ v ∈ X.L', v ≠ 0 → ε ≤ ∑ τ, X.maj x τ (_root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ.1 v)) :
    ∃ v : Fin r → Fin r → E, (∀ i, v i ∈ X.L') ∧ LinearIndependent E v ∧
      ∀ i, ∑ τ, X.maj x τ (_root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ.1 (v i)) ≤
        (2 * _root_.ReciprocityTheory.ChartRestriction.G.FD.fdeg E * r : ℝ) ^ 4 * _root_.ReciprocityTheory.ChartRestriction.G.FD.dE E ^ 2 / (4 * ε) := by
  classical
  have hspan : span E (X.L' : Set (Fin r → E)) = ⊤ := by
    rw [eq_top_iff, ← X.toData.Λ_span]
    refine span_le.mpr fun y hy => ?_
    have hNA : (X.NA : E) ≠ 0 := by exact_mod_cast X.NA_pos.ne'
    have h := X.NA_sub y hy
    have hy' : y = (X.NA : E)⁻¹ • ((X.NA : E) • y) := by
      rw [smul_smul, inv_mul_cancel₀ hNA, one_smul]
    rw [hy']
    refine Submodule.smul_mem _ _ (subset_span ?_)
    rw [Nat.cast_smul_eq_nsmul]
    rwa [Nat.cast_smul_eq_nsmul] at h
  obtain ⟨b, hb⟩ := _root_.GlobalTheory.ShortVectors.exists_basis X.L' X.L'_fg hspan
  let B := _root_.GlobalTheory.ThickPoint.majForm X.toData x hx
  have hBs : B.IsSymm :=
    LinearMap.BilinForm.isSymm_iff.mpr ⟨fun u v => _root_.ReciprocityTheory.ChartRestriction.G.FD.MajorantOperators.gI_comm hx u v⟩
  have hBp : ∀ u, 0 ≤ B u u := fun u => by
    rw [_root_.GlobalTheory.ThickPoint.majForm_apply, _root_.ReciprocityTheory.ChartRestriction.G.FD.MajorantOperators.gI_self hx]
    exact Finset.sum_nonneg fun τ _ => _root_.ReciprocityTheory.ChartRestriction.G.FD.MajorantOperators.maj_nonneg hx τ _
  have hdim : finrank ℝ (X.Ψ → Fin r → ℂ) = 2 * _root_.ReciprocityTheory.ChartRestriction.G.FD.fdeg E * r := by
    have hc := _root_.ReciprocityTheory.ChartRestriction.G.FD.QuadraticCoefficientForms.card_Psi X.toData
    rw [Fintype.card_coe] at hc
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, hc]
    ring
  obtain ⟨Φ, hΦ⟩ := _root_.GlobalTheory.ThickPoint.exists_euclidean_real hdim B hBs hBp
  let φ := Φ.toAddMonoidHom.comp (_root_.GlobalTheory.ThickPoint.embHom X.toData)
  let ψ := Φ.toAddMonoidHom.comp (_root_.GlobalTheory.ThickPoint.reflHom X.toData x)
  have hφψ : ∀ u v, inner ℝ (φ u) (ψ v) = (_root_.GlobalTheory.ThickPoint.traceFormOf X.Gm u v : ℝ) := by
    intro u v
    simp only [φ, ψ, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
    rw [hΦ, _root_.GlobalTheory.ThickPoint.majForm_apply, _root_.GlobalTheory.ThickPoint.pair_eq _ _ hx]
  have hself : ∀ w, _root_.ReciprocityTheory.ChartRestriction.G.FD.MajorantOperators.gI x (_root_.GlobalTheory.ThickPoint.embHom X.toData w)
      (_root_.GlobalTheory.ThickPoint.embHom X.toData w) = ∑ τ, X.maj x τ (_root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ.1 w) := by
    intro w
    rw [_root_.ReciprocityTheory.ChartRestriction.G.FD.MajorantOperators.gI_self hx]
    rfl
  have hφn : ∀ w, ‖φ w‖ ^ 2 = ∑ τ, X.maj x τ (_root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ.1 w) := by
    intro w
    rw [← real_inner_self_eq_norm_sq]
    simp only [φ, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
    rw [hΦ, _root_.GlobalTheory.ThickPoint.majForm_apply, hself]
  have hψn : ∀ w, ‖ψ w‖ ^ 2 = 4 * ∑ τ, X.maj x τ (_root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ.1 w) := by
    intro w
    have hrefl : _root_.GlobalTheory.ThickPoint.reflHom X.toData x w =
        (2 : ℝ) • fun τ => X.jp x τ (_root_.GlobalTheory.ThickPoint.embHom X.toData w τ) := by
      funext τ i
      simp [_root_.GlobalTheory.ThickPoint.reflHom]
    have hjj : _root_.ReciprocityTheory.ChartRestriction.G.FD.MajorantOperators.gI x (fun τ => X.jp x τ (_root_.GlobalTheory.ThickPoint.embHom X.toData w τ))
        (fun τ => X.jp x τ (_root_.GlobalTheory.ThickPoint.embHom X.toData w τ)) =
        _root_.ReciprocityTheory.ChartRestriction.G.FD.MajorantOperators.gI x (_root_.GlobalTheory.ThickPoint.embHom X.toData w) (_root_.GlobalTheory.ThickPoint.embHom X.toData w) := by
      unfold _root_.ReciprocityTheory.ChartRestriction.G.FD.MajorantOperators.gI
      refine Finset.sum_congr rfl fun τ _ => ?_
      change (_root_.ReciprocityTheory.ChartRestriction.G.FD.hermC (τ : E →+* ℂ) X.Gm (X.jp x τ (X.jp x τ _)) (X.jp x τ _)).re =
        (_root_.ReciprocityTheory.ChartRestriction.G.FD.hermC (τ : E →+* ℂ) X.Gm (X.jp x τ _) _).re
      rw [_root_.ReciprocityTheory.ChartRestriction.G.FD.Data.hermC_jp_jp _ hx]
    rw [← real_inner_self_eq_norm_sq]
    simp only [ψ, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
    rw [hΦ, _root_.GlobalTheory.ThickPoint.majForm_apply, hrefl, _root_.ReciprocityTheory.ChartRestriction.G.FD.MajorantOperators.gI_smul_left, _root_.ReciprocityTheory.ChartRestriction.G.FD.MajorantOperators.gI_comm hx, _root_.ReciprocityTheory.ChartRestriction.G.FD.MajorantOperators.gI_smul_left, hjj, hself]
    ring
  have hdE : _root_.ReciprocityTheory.ChartRestriction.G.FD.dE E = ((discr E).natAbs : ℝ) := by
    unfold _root_.ReciprocityTheory.ChartRestriction.G.FD.dE
    simp [Nat.cast_natAbs]
  have hdpos : 0 < _root_.ReciprocityTheory.ChartRestriction.G.FD.dE E := by
    rw [hdE]
    exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero E)
  set lam : ℝ := 2 * √ε / _root_.ReciprocityTheory.ChartRestriction.G.FD.dE E with hlamdef
  have hlam : 0 < lam := by positivity
  have hmin' : ∀ u, u ≠ 0 → (∀ j, ∃ k : ℤ, _root_.GlobalTheory.ThickPoint.traceFormOf X.Gm u (b j) = k) →
      lam ^ 2 ≤ ‖ψ u‖ ^ 2 := by
    intro u hu0 hint
    have hL : ∀ y ∈ X.L', ∃ k : ℤ, _root_.GlobalTheory.ThickPoint.traceFormOf X.Gm u y = k := by
      intro y hy
      rw [← hb] at hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        exact hint j
      | zero => exact ⟨0, by simp⟩
      | add y z _ _ hy hz =>
        obtain ⟨k, hk⟩ := hy
        obtain ⟨l, hl⟩ := hz
        exact ⟨k + l, by rw [map_add, hk, hl]; push_cast; ring⟩
      | smul n y _ hy =>
        obtain ⟨k, hk⟩ := hy
        exact ⟨n * k, by rw [map_zsmul, hk]; push_cast; simp⟩
    have hD : ∀ y ∈ X.L', _root_.ReciprocityTheory.ChartRestriction.G.FD.herm X.Gm u y ∈
        (↑(differentIdeal ℤ (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E)⁻¹ := by
      intro y hy
      refine _root_.GlobalTheory.TraceDualMin.mem_inv_different fun a => ?_
      let a' : 𝓞 E := ⟨_root_.ReciprocityTheory.ChartRestriction.G.FD.cc (a : E), _root_.GlobalTheory.TraceDualMin.isIntegral_cc (RingOfIntegers.isIntegral_coe a)⟩
      obtain ⟨k, hk⟩ := hL _ (X.L'.smul_mem a' hy)
      refine ⟨k, ?_⟩
      rw [← hk, _root_.GlobalTheory.ThickPoint.traceFormOf_apply, ← algebraMap_smul E a' y]
      change _ = Algebra.trace ℚ E (_root_.ReciprocityTheory.ChartRestriction.G.FD.herm X.Gm u (_root_.ReciprocityTheory.ChartRestriction.G.FD.cc (a : E) • y))
      rw [_root_.ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.herm_smul_right, _root_.GlobalTheory.TraceDualMin.cc_cc, mul_comm]
    set N : E := ((discr E).natAbs : E) with hN
    have hNu : N • u ∈ X.L' := X.L'_dual _ fun y hy => by
      rw [_root_.ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.herm_smul_left]
      exact isIntegral_natAbs_discr_mul_of_mem_inv_differentIdeal (hD y hy)
    have hN0 : N ≠ 0 := by
      rw [hN]
      exact_mod_cast Int.natAbs_ne_zero.mpr (discr_ne_zero E)
    have hε' := hmin _ hNu (smul_ne_zero hN0 hu0)
    have hemb : ∀ τ : X.Ψ, _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ.1 (N • u) =
        (((discr E).natAbs : ℝ) : ℂ) • _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ.1 u := fun τ => by
      funext i
      simp only [_root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb, hN, Pi.smul_apply, smul_eq_mul, map_mul, map_natCast,
        Complex.ofReal_natCast]
    simp only [hemb, _root_.ReciprocityTheory.ChartRestriction.G.FD.UnipotentCoefficientShift.maj_smul hx] at hε'
    rw [← Finset.mul_sum, ← hdE] at hε'
    rw [hψn, hlamdef, div_pow, mul_pow, Real.sq_sqrt hε.le, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨v, hvL, hvli, hvle⟩ := _root_.GlobalTheory.ThickPoint.transference_pair b
    (_root_.GlobalTheory.ThickPoint.traceFormOf X.Gm) (_root_.GlobalTheory.ThickPoint.traceFormOf_isSymm X.Gm_herm)
    (_root_.GlobalTheory.ThickPoint.traceFormOf_nondegenerate X.Gm_herm X.Gm_det) φ ψ hφψ lam hlam hmin'
  have hbound : ∀ i, ∑ τ, X.maj x τ (_root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ.1 (v i)) ≤
      (2 * _root_.ReciprocityTheory.ChartRestriction.G.FD.fdeg E * r : ℝ) ^ 4 * _root_.ReciprocityTheory.ChartRestriction.G.FD.dE E ^ 2 / (4 * ε) := by
    intro i
    rw [← hφn]
    refine (hvle i).trans (le_of_eq ?_)
    rw [hlamdef, div_pow, div_pow, mul_pow, Real.sq_sqrt hε.le]
    push_cast
    field_simp
    ring
  have hfin : Fintype.card (Fin (2 * _root_.ReciprocityTheory.ChartRestriction.G.FD.fdeg E * r)) = finrank ℚ (Fin r → E) := by
    rw [Fintype.card_fin, Module.finrank_pi_fintype]
    simp [_root_.GlobalTheory.ShortVectors.finrank_eq]
    ring
  have hQ : span ℚ (Set.range v) = ⊤ := hvli.span_eq_top_of_card_eq_finrank' hfin
  have hE : span E (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ span ℚ (Set.range v) := hQ ▸ Submodule.mem_top
    exact Submodule.span_le_restrictScalars ℚ E _ hz
  obtain ⟨s, hsv, hss, hsli⟩ := exists_linearIndependent E (Set.range v)
  let bs : Basis s E (Fin r → E) :=
    Basis.mk hsli (by rw [Subtype.range_coe, hss, hE])
  let e : s ≃ Fin r := bs.indexEquiv (Pi.basisFun E (Fin r))
  refine ⟨fun i => (e.symm i : Fin r → E), fun i => ?_, hsli.comp _ e.symm.injective, fun i => ?_⟩
  · obtain ⟨k, hk⟩ := hsv (e.symm i).2
    show (e.symm i : Fin r → E) ∈ X.L'
    rw [← hk]
    exact (hb _).mp (hvL k)
  · obtain ⟨k, hk⟩ := hsv (e.symm i).2
    show ∑ τ, X.maj x τ (_root_.ReciprocityTheory.ChartRestriction.G.FD.Data.emb τ.1 (e.symm i : Fin r → E)) ≤ _
    rw [← hk]
    exact hbound k
end _root_.GlobalTheory
end GlobalTheory

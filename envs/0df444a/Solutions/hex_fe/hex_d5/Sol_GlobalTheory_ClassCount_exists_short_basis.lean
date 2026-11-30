-- Prove2me | solution 1 for GlobalTheory.ClassCount.exists_short_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:45:43.43339+00:00
-- url     : https://prove2.me/submissions/1a9175da-38c1-4391-b982-0ec7d5437c55

import Mathlib
import Definitions.hex_b2.hex_22.Def_ReciprocityTheory_SemistableReduction_SemiAll
import Definitions.hex_98.hex_1b.Def_ReciprocityTheory_SemistableReduction_SemiDegZ
import Definitions.hex_91.hex_45.Def_ReciprocityTheory_SemistableReduction_LatTest
import Definitions.hex_83.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmApproximationTransference
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetTypesOfBoundedBases
import Definitions.hex_52.hex_35.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetSelfDualClassesHerm
import Theorems.hex_53.hex_29.Thm_GlobalTheory_ClassCount_exists_coord
import Theorems.hex_d2.hex_dd.Thm_GlobalTheory_ClassCount_emb_h
import Theorems.hex_a9.hex_96.Thm_GlobalTheory_ClassCount_isHermitian_map
import Theorems.hex_d6.hex_98.Thm_GlobalTheory_ClassCount_embedding_injective
import Theorems.hex_bf.hex_63.Thm_GlobalTheory_ClassCount_embedding_cmType
import Theorems.hex_fc.hex_51.Thm_GlobalTheory_ClassCount_card_infinitePlace
import Theorems.hex_5f.hex_d0.Thm_GlobalTheory_ClassCount_sum_hq_eq
import Theorems.hex_fd.hex_1f.Thm_GlobalTheory_CMTransference_discr_smul_mem
import Theorems.hex_b0.hex_97.Thm_GlobalTheory_CMTransference_majSq_intCast_smul
import Theorems.hex_46.hex_59.Thm_GlobalTheory_CMTransference_norm_emb_sq
import Theorems.hex_f0.hex_12.Thm_GlobalTheory_CMTransference_traceForm_apply
import Theorems.hex_c0.hex_68.Thm_GlobalTheory_CMTransference_trace_eq_two_mul_sum_re
import Theorems.hex_f4.hex_b1.Thm_GlobalTheory_ShortVectors_exists_basis
import Theorems.hex_e4.hex_7a.Thm_GlobalTheory_ShortVectors_finrank_eq
import Theorems.hex_05.hex_1f.Thm_GlobalTheory_ThickPoint_discr_smul_mem
import Theorems.hex_30.hex_a3.Thm_GlobalTheory_ThickPoint_transference_pair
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
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
import Theorems.hex_65.hex_76.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_exists_coord
import Theorems.hex_0e.hex_97.Thm_ReciprocityTheory_MultiplicativeHeights_SemiPt_detG_ne_zero
import Theorems.hex_f4.hex_6d.Thm_ReciprocityTheory_MultiplicativeHeights_SemiPt_no_line
import Theorems.hex_48.hex_dd.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_last
import Theorems.hex_38.hex_bd.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_mid
import Theorems.hex_d6.hex_2e.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_zero
import Theorems.hex_18.hex_92.Thm_ReciprocityTheory_MultiplicativeHeights_wa_symm
import Theorems.hex_02.hex_29.Thm_euclidean_basis_exists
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
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_last
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_mid
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_zero



set_option autoImplicit false
open NumberField Matrix Module Submodule ReciprocityTheory.MultiplicativeHeights ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.FD (herm cc fdeg dE)
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open GlobalTheory.ClassCount
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {r : ℕ}
open CMTransference
namespace GlobalTheory.ClassCount
theorem _root_.solution {S : HermForm K r} {L : Submodule (𝓞 K) (Fin r → K)}
    (hL : IsLattice L) (hsd : IsSelfDual S L) (M : Majorant S) {ε : ℝ} (hε : 0 < ε)
    (hmin : ∀ v ∈ L, v ≠ 0 → ε ≤ (∑ σ : K →+* ℂ, hq (M.H σ) (embVec σ v)) / 2) :
    ∃ v : Fin r → Fin r → K, (∀ i, v i ∈ L) ∧ LinearIndependent K v ∧
      ∀ i, (∑ σ : K →+* ℂ, hq (M.H σ) (embVec σ (v i))) / 2 ≤
        (2 * fdeg K * r : ℝ) ^ 4 * dE K ^ 2 / (4 * ε) := by
  have hdet := SemiPt.detG_ne_zero S L hL hsd
  let σ : InfinitePlace K → K →+* ℂ := fun w => w.embedding
  choose C D hC hD hCD using fun w => exists_coord (M.posDef (σ w)) (isHermitian_map S (σ w))
    (by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact (map_ne_zero _).2 hdet)
    (M.major (σ w))
  have hQC : ∀ x, majSq σ C x = (∑ τ : K →+* ℂ, hq (M.H τ) (embVec τ x)) / 2 := fun x => by
    rw [sum_hq_eq, majSq]; simp only [hC, σ]; ring
  have hQD : ∀ x, majSq σ D x = (∑ τ : K →+* ℂ, hq (M.H τ) (embVec τ x)) / 2 := fun x => by
    rw [sum_hq_eq, majSq]; simp only [hD, σ]; ring
  obtain ⟨b, hb⟩ := ShortVectors.exists_basis L hL.1 hL.2
  have hV : finrank ℝ (EuclideanSpace ℂ (InfinitePlace K × Fin r)) = 2 * fdeg K * r := by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex, finrank_euclideanSpace,
      Fintype.card_prod, Fintype.card_fin, card_infinitePlace, mul_assoc]
  let θ := ((stdOrthonormalBasis ℝ (EuclideanSpace ℂ (InfinitePlace K × Fin r))).reindex
    (finCongr hV)).repr
  have hsymm : (traceForm S).IsSymm := ⟨fun x y => by
    have h : ∀ x y, (traceForm S x y : ℝ) = 2 * ∑ w, (σ w (S.h x y)).re := fun x y =>
      trace_eq_two_mul_sum_re embedding_injective embedding_cmType _
    have : (traceForm S x y : ℝ) = traceForm S y x := by
      rw [h, h, wa_symm S x y]
      simp only [S.c_emb, Complex.conj_re]
    exact_mod_cast this⟩
  have hn : (traceForm S).Nondegenerate := by
    refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun z hz => ?_
    by_contra hz0
    refine SemiPt.no_line L hL.1 ((discr K : K) • z)
      (smul_ne_zero (by exact_mod_cast discr_ne_zero K) hz0) fun t => ?_
    rw [smul_comm]
    refine discr_smul_mem hsd fun y _ => ⟨0, ?_⟩
    rw [traceForm_apply, h_smul_left, ← h_smul_right, ← traceForm_apply, hz, Int.cast_zero]
  have hd0 : (discr K : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero K
  have hd : 0 < dE K := abs_pos.mpr hd0
  have hd2 : dE K ^ 2 = (discr K : ℝ) ^ 2 := sq_abs _
  have hs := Real.sqrt_pos.mpr hε
  let φ := θ.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (emb σ C)
  let ψ := θ.toLinearEquiv.toLinearMap.toAddMonoidHom.comp ((2 : ℕ) • emb σ D)
  have hφ : ∀ x, φ x = θ (emb σ C x) := fun _ => rfl
  have hψ : ∀ x, ψ x = θ ((2 : ℝ) • emb σ D x) := fun x => by
    rw [two_smul, ← two_nsmul]; rfl
  obtain ⟨v, hv, hli, hle⟩ := ThickPoint.transference_pair b (traceForm S) hsymm hn φ ψ
    (fun x y => by
      rw [hφ, hψ, θ.inner_map_map, real_inner_smul_right, traceForm_apply,
        trace_eq_two_mul_sum_re embedding_injective embedding_cmType, PiLp.inner_apply,
        Fintype.sum_prod_type]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [emb_h, ← hCD w, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.inner, mul_comm]
      rfl)
    (2 * √ε / dE K) (by positivity) (by
      intro u hu hk
      have hmem : ((discr K : ℤ) : K) • u ∈ L := by
        refine discr_smul_mem hsd fun y hy => ?_
        obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).1 ((hb y).2 hy)
        choose k hk using hk
        refine ⟨∑ j, c j * k j, ?_⟩
        rw [map_sum]
        simp only [map_zsmul, hk]
        simp
      have h := hmin _ hmem (smul_ne_zero (by exact_mod_cast discr_ne_zero K) hu)
      rw [← hQD, majSq_intCast_smul] at h
      rw [hψ, θ.norm_map, norm_smul, mul_pow, norm_emb_sq, div_pow, mul_pow, Real.sq_sqrt hε.le,
        hd2, div_le_iff₀ (by positivity), Real.norm_ofNat]
      linarith)
  obtain ⟨s, hs1, hs2, -⟩ := euclidean_basis_exists K (Fin r → K) _ v hli (by
    simp [ShortVectors.finrank_eq])
  have hsr : s.card = r := by simpa using hs1
  let e : Fin r ≃ s := (s.equivFinOfCardEq hsr).symm
  refine ⟨fun i => v (e i), fun i => (hb _).1 (hv _), hs2.comp e e.injective, fun i => ?_⟩
  have h := hle (e i)
  rw [hφ, θ.norm_map, norm_emb_sq, hQC] at h
  refine h.trans (le_of_eq ?_)
  rw [div_pow, div_pow, mul_pow 2 (√ε), Real.sq_sqrt hε.le]
  push_cast
  field_simp
  ring
end GlobalTheory.ClassCount

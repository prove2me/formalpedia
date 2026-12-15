-- Prove2me | solution 1 for SpedalieriQHT.footnote_20
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:14:00.398953+00:00
-- url     : https://prove2.me/submissions/6e7c849f-75e6-439f-a9d1-db91f4332d64

import Mathlib
import Definitions.hex_03.hex_7e.Def_HayashiHoeffding_elog
import Definitions.hex_ee.hex_20.Def_HayashiHoeffding_IsDensityOp
import Definitions.hex_fc.hex_60.Def_SpedalieriQHT_pureState
import Definitions.hex_cb.hex_1b.Def_SpedalieriQHT_pureFidelity
import Definitions.hex_e7.hex_12.Def_SpedalieriQHT_sOverlap
import Definitions.hex_e6.hex_8f.Def_SpedalieriQHT_hoeffdingP
import Definitions.hex_21.hex_b5.Def_SpedalieriQHT_qhb
import Definitions.hex_0a.hex_c3.Def_SpedalieriQHT_fidelityBound
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02

open HayashiHoeffding (elog IsDensityOp)
open QAlgorithms.Papers.Independent.Next46.P02 SpedalieriQHT


noncomputable def E150term (F r s : ℝ) : EReal :=
  (((-(r * s) : ℝ) : EReal) - elog F) / ((1 - s : ℝ) : EReal)

lemma E150_term_pos {F : ℝ} (hF : 0 < F) (r s : ℝ) :
    E150term F r s = (((-(r * s) - Real.log F) / (1 - s) : ℝ) : EReal) := by
  unfold E150term elog
  rw [if_pos hF, ← EReal.coe_sub, ← EReal.coe_div]

lemma E150_term_nonpos {F : ℝ} (hF : F ≤ 0) (r s : ℝ) (hs : s < 1) :
    E150term F r s = ⊤ := by
  unfold E150term elog
  rw [if_neg (not_lt.mpr hF)]
  have : (0:ℝ) < 1 - s := by linarith
  rw [EReal.sub_bot (EReal.coe_ne_bot _)]
  exact EReal.top_div_of_pos_ne_top (by exact_mod_cast this) (EReal.coe_ne_top _)

lemma E150_cf (F r : ℝ) (I : Set ℝ) (h1 : Set.Ioo (0:ℝ) 1 ⊆ I) (h2 : I ⊆ Set.Ico (0:ℝ) 1) :
    (⨆ s ∈ I, E150term F r s) = if -elog F ≤ (r : EReal) then -elog F else ⊤ := by
  have hmem : (1/2 : ℝ) ∈ Set.Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  by_cases hF : F ≤ 0
  · have he : elog F = ⊥ := by unfold elog; rw [if_neg (not_lt.mpr hF)]
    rw [he, EReal.neg_bot, if_neg (by simp)]
    refine top_unique ?_
    calc (⊤ : EReal) = E150term F r (1/2) := (E150_term_nonpos hF r _ (by norm_num)).symm
      _ ≤ _ := le_iSup₂_of_le (1/2) (h1 hmem) le_rfl
  · push Not at hF
    have he : elog F = ((Real.log F : ℝ) : EReal) := by unfold elog; rw [if_pos hF]
    rw [he, ← EReal.coe_neg]
    have key : ∀ s : ℝ, s ∈ Set.Ico (0:ℝ) 1 →
        E150term F r s = ((-Real.log F + (-Real.log F - r) * (s / (1 - s)) : ℝ) : EReal) := by
      intro s hs
      rw [E150_term_pos hF]
      congr 1
      have : (1 - s) ≠ 0 := by linarith [hs.2]
      field_simp
      ring
    have hpar : ∀ δ : ℝ, 0 < δ → δ / (1 + δ) ∈ Set.Ioo (0:ℝ) 1 ∧
        (δ / (1 + δ)) / (1 - δ / (1 + δ)) = δ := by
      intro δ hδ
      refine ⟨⟨by positivity, ?_⟩, ?_⟩
      · rw [div_lt_one (by positivity)]; linarith
      · field_simp; ring
    split_ifs with hc
    · have hc' : -Real.log F ≤ r := by exact_mod_cast hc
      apply le_antisymm
      · refine iSup₂_le fun s hs => ?_
        rw [key s (h2 hs)]
        have h0 : 0 ≤ s / (1 - s) := div_nonneg (h2 hs).1 (by linarith [(h2 hs).2])
        exact_mod_cast (by nlinarith : -Real.log F + (-Real.log F - r) * (s / (1 - s)) ≤ -Real.log F)
      · by_contra hlt
        push Not at hlt
        obtain ⟨q, hq1, hq2⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
        have hq2' : (⨆ s ∈ I, E150term F r s) < q := hq1
        have hqL : q < -Real.log F := by exact_mod_cast hq2
        set δ := (-Real.log F - q) / (r - (-Real.log F) + 1) with hδ
        have hδpos : 0 < δ := div_pos (by linarith) (by linarith)
        obtain ⟨hs, hs2⟩ := hpar δ hδpos
        have := le_iSup₂_of_le (f := fun s (_ : s ∈ I) => E150term F r s) (δ / (1 + δ)) (h1 hs) le_rfl
        rw [key _ (h2 (h1 hs)), hs2] at this
        have h3 := lt_of_le_of_lt this hq2'
        have h3' : -Real.log F + (-Real.log F - r) * δ < q := by exact_mod_cast h3
        have h4 : (r - (-Real.log F) + 1) * δ = -Real.log F - q := by
          have hne : r - (-Real.log F) + 1 ≠ 0 := by linarith
          rw [hδ]; field_simp
        nlinarith
    · have hc' : r < -Real.log F := by
        by_contra h; push Not at h; exact hc (by exact_mod_cast h)
      refine top_unique (le_of_forall_lt fun c hc2 => ?_)
      obtain ⟨q, hq1, hq2⟩ := EReal.lt_iff_exists_real_btwn.mp hc2
      set δ := (|q - (-Real.log F)| + 1) / (-Real.log F - r) with hδ
      have hδpos : 0 < δ := div_pos (by positivity) (by linarith)
      obtain ⟨hs, hs2⟩ := hpar δ hδpos
      have := le_iSup₂_of_le (f := fun s (_ : s ∈ I) => E150term F r s) (δ / (1 + δ)) (h1 hs) le_rfl
      rw [key _ (h2 (h1 hs)), hs2] at this
      refine lt_of_lt_of_le hq1 (le_trans ?_ this)
      have h4 : (-Real.log F - r) * δ = |q - (-Real.log F)| + 1 := by
        have hne : -Real.log F - r ≠ 0 := by linarith
        rw [hδ]; field_simp
      have := le_abs_self (q - (-Real.log F))
      exact_mod_cast (by nlinarith : q ≤ -Real.log F + (-Real.log F - r) * δ)


section E150
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma E150_pure_nonneg (ψ : H) : 0 ≤ pureState ψ := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  exact InnerProductSpace.isPositive_rankOne_self ψ

lemma E150_pure_idem {ψ : H} (hψ : ‖ψ‖ = 1) : pureState ψ * pureState ψ = pureState ψ :=
  InnerProductSpace.isIdempotentElem_rankOne_self hψ

lemma E150_pure_rpow {ψ : H} (hψ : ‖ψ‖ = 1) {s : ℝ} (hs : 0 < s) :
    pureState ψ ^ s = pureState ψ := by
  have h0 := E150_pure_nonneg ψ
  rw [CFC.rpow_eq_cfc_real h0]
  conv_rhs => rw [← cfc_id ℝ (pureState ψ) (IsSelfAdjoint.of_nonneg h0)]
  apply cfc_congr
  intro x hx
  have := IsIdempotentElem.spectrum_subset ℝ (E150_pure_idem hψ : IsIdempotentElem (pureState ψ)) hx
  rcases this with h | h
  · simp [h, Real.zero_rpow hs.ne']
  · simp only [Set.mem_singleton_iff] at h; simp [h]

lemma E150_trace_pure_mul (ψ : H) (A : H →L[ℂ] H) :
    basisOperatorTrace (pureState ψ * A) = inner ℂ ψ (A ψ) := by
  unfold basisOperatorTrace basisDiagonal
  have := (referenceBasis (F := ℂ) (H := H)).hasSum_inner_mul_inner (ContinuousLinearMap.adjoint A ψ) ψ
  refine HasSum.tsum_eq ?_
  convert this using 1
  · funext i
    simp [pureState, InnerProductSpace.rankOne_apply, ContinuousLinearMap.adjoint_inner_left, inner_smul_right, mul_comm]
  · simp [ContinuousLinearMap.adjoint_inner_left]

lemma E150_trace_mul_pure (ψ : H) (A : H →L[ℂ] H) :
    basisOperatorTrace (A * pureState ψ) = inner ℂ ψ (A ψ) := by
  unfold basisOperatorTrace basisDiagonal
  have := (referenceBasis (F := ℂ) (H := H)).hasSum_inner_mul_inner ψ (A ψ)
  refine HasSum.tsum_eq ?_
  convert this using 1
  funext i
  simp [pureState, InnerProductSpace.rankOne_apply, inner_smul_right, map_smul]
  
end E150

section E150b
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma E150_hs_bound {I : Type*} (e : HilbertBasis I ℂ H) (b : H →L[ℂ] H) {T : ℝ}
    (hT : HasSum (fun i => ‖b (e i)‖ ^ 2) T) (v : H) : ‖b v‖ ^ 2 ≤ T * ‖v‖ ^ 2 := by
  have h1 : HasSum (fun i => inner ℂ (e i) v • b (e i)) (b v) := by
    have := (e.hasSum_repr v).mapL b
    simpa [HilbertBasis.repr_apply_apply] using this
  have h3 : Filter.Tendsto (fun J : Finset I => ‖∑ i ∈ J, inner ℂ (e i) v • b (e i)‖ ^ 2)
      Filter.atTop (nhds (‖b v‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto _).comp h1
  refine le_of_tendsto h3 (Filter.Eventually.of_forall fun J => ?_)
  calc ‖∑ i ∈ J, inner ℂ (e i) v • b (e i)‖ ^ 2
      ≤ (∑ i ∈ J, ‖inner ℂ (e i) v‖ * ‖b (e i)‖) ^ 2 := by
        gcongr
        refine (norm_sum_le _ _).trans ?_
        gcongr with i
        exact (norm_smul _ _).le
    _ ≤ (∑ i ∈ J, ‖inner ℂ (e i) v‖ ^ 2) * (∑ i ∈ J, ‖b (e i)‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ ‖v‖ ^ 2 * T := by
        gcongr
        · exact Orthonormal.sum_inner_products_le v e.orthonormal
        · exact sum_le_hasSum J (fun i _ => by positivity) hT
    _ = T * ‖v‖ ^ 2 := mul_comm _ _

lemma E150_density_le_one {ρ : H →L[ℂ] H} (hρ : IsDensityOp ρ) : ρ ≤ 1 := by
  obtain ⟨h0, -, h1⟩ := hρ
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h0
  have hsum : Summable (fun i : basisIndex ℂ H => basisDiagonal referenceBasis ρ i) := by
    by_contra h
    have := tsum_eq_zero_of_not_summable h
    unfold basisOperatorTrace at h1
    rw [this] at h1
    exact zero_ne_one h1
  have hdiag : ∀ i : basisIndex ℂ H, basisDiagonal (referenceBasis (F := ℂ) (H := H)) ρ i
      = ((‖b (referenceBasis i)‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    unfold basisDiagonal
    rw [hb]
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_apply]
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    simp
  have hT : HasSum (fun i : basisIndex ℂ H => ‖b (referenceBasis i)‖ ^ 2) 1 := by
    have := hsum.hasSum
    have h1' : (∑' i : basisIndex ℂ H, basisDiagonal (referenceBasis (F := ℂ) (H := H)) ρ i) = 1 := h1
    rw [h1'] at this
    have := Complex.hasSum_re this
    rw [Complex.one_re] at this
    convert this using 1
    funext i
    rw [hdiag]; exact (Complex.ofReal_re _).symm
  have hsa : IsSelfAdjoint (1 - ρ) := (IsSelfAdjoint.one _).sub (IsSelfAdjoint.of_nonneg h0)
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff']
  refine ⟨hsa, fun x => ?_⟩
  have := E150_hs_bound referenceBasis b hT x
  have hx : inner ℂ ((1 - ρ) x) x = ((‖x‖ ^ 2 - ‖b x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hb]
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.mul_apply, inner_sub_left]
    rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    simp
  rw [hx]; exact_mod_cast (by linarith : (0:ℝ) ≤ ‖x‖ ^ 2 - ‖b x‖ ^ 2)

end E150b

section E150c
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma E150_spec {ρ : H →L[ℂ] H} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {x : ℝ}
    (hx : x ∈ spectrum ℝ ρ) : 0 ≤ x ∧ x ≤ 1 := by
  refine ⟨spectrum_nonneg_of_nonneg h0 hx, ?_⟩
  rcases subsingleton_or_nontrivial H with hH | hH
  · have : Subsingleton (H →L[ℂ] H) := inferInstance
    rw [spectrum.of_subsingleton] at hx
    exact absurd hx (Set.notMem_empty _)
  have hn : ‖ρ‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg ρ h0).mpr h1
  exact (Real.le_norm_self x).trans ((spectrum.norm_le_norm_of_mem hx).trans hn)

lemma E150_cont_rpow {ρ : H →L[ℂ] H} {t : ℝ} (ht0 : 0 ≤ t) :
    ContinuousOn (fun x : ℝ => x ^ t) (spectrum ℝ ρ) :=
  (Real.continuous_rpow_const ht0).continuousOn

lemma E150_le_rpow {ρ : H →L[ℂ] H} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ρ ≤ ρ ^ t := by
  rw [CFC.rpow_eq_cfc_real h0]
  conv_lhs => rw [← cfc_id ℝ ρ (IsSelfAdjoint.of_nonneg h0)]
  refine cfc_mono (fun x hx => ?_) continuousOn_id (E150_cont_rpow ht0)
  obtain ⟨hx0, hx1⟩ := E150_spec h0 h1 hx
  simp only [id]
  rcases hx0.eq_or_lt with h | h
  · subst h
    rcases ht0.eq_or_lt with h' | h'
    · subst h'; simp
    · rw [Real.zero_rpow h'.ne']
  · calc x = x ^ (1:ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ t := Real.rpow_le_rpow_of_exponent_ge h hx1 ht1

lemma E150_rpow_le {ρ : H →L[ℂ] H} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ρ ^ t ≤ ρ + algebraMap ℝ (H →L[ℂ] H) (1 - t) := by
  have hsa := IsSelfAdjoint.of_nonneg h0
  rw [CFC.rpow_eq_cfc_real h0]
  have : ρ + algebraMap ℝ (H →L[ℂ] H) (1 - t) = cfc (fun x : ℝ => x + (1 - t)) ρ := by
    have := cfc_add_const (1 - t) id ρ continuousOn_id hsa
    rw [cfc_id ℝ ρ hsa] at this
    exact this.symm
  rw [this]
  refine cfc_mono (fun x hx => ?_) (E150_cont_rpow ht0) (by fun_prop)
  obtain ⟨hx0, hx1⟩ := E150_spec h0 h1 hx
  have := Real.geom_mean_le_arith_mean2_weighted (w₁ := t) (w₂ := 1 - t) (p₁ := x) (p₂ := 1)
    ht0 (by linarith) hx0 zero_le_one (by ring)
  simp only [Real.one_rpow, mul_one] at this
  nlinarith

lemma E150_expect_mono {A B : H →L[ℂ] H} (h : A ≤ B) (ψ : H) :
    (inner ℂ ψ (A ψ)).re ≤ (inner ℂ ψ (B ψ)).re := by
  have := (ContinuousLinearMap.le_def _ _ |>.mp h).re_inner_nonneg_right ψ
  simp only [ContinuousLinearMap.sub_apply, inner_sub_right, map_sub, RCLike.re_to_complex] at this
  linarith

end E150c

section E150d
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma E150_re_inner_one {ψ : H} (hψ : ‖ψ‖ = 1) : (inner ℂ ψ ((1 : H →L[ℂ] H) ψ)).re = 1 := by
  simp [inner_self_eq_norm_sq_to_K, hψ]

lemma E150_sO_pr {ρ : H →L[ℂ] H} {ψ : H} (hψ : ‖ψ‖ = 1) {s : ℝ} (hs : s < 1) :
    sOverlap ρ (pureState ψ) s = (inner ℂ ψ ((ρ ^ s) ψ)).re := by
  unfold sOverlap
  rw [E150_pure_rpow hψ (by linarith), E150_trace_mul_pure]

lemma E150_sO_rp {ρ : H →L[ℂ] H} {ψ : H} (hψ : ‖ψ‖ = 1) {s : ℝ} (hs : 0 < s) :
    sOverlap (pureState ψ) ρ s = (inner ℂ ψ ((ρ ^ (1 - s)) ψ)).re := by
  unfold sOverlap
  rw [E150_pure_rpow hψ hs, E150_trace_pure_mul]

lemma E150_sO_rp0 {ρ : H →L[ℂ] H} (hρ : IsDensityOp ρ) {ψ : H} :
    sOverlap (pureState ψ) ρ 0 = 1 := by
  unfold sOverlap
  rw [CFC.rpow_zero _ (E150_pure_nonneg ψ), sub_zero, CFC.rpow_one _ hρ.1, one_mul]
  have := hρ.2.2
  rw [this]; simp

lemma E150_expect_exp {ρ : H →L[ℂ] H} {ψ : H} (hψ : ‖ψ‖ = 1) (c : ℝ) :
    (inner ℂ ψ ((ρ + algebraMap ℝ (H →L[ℂ] H) c) ψ)).re = (inner ℂ ψ (ρ ψ)).re + c := by
  have : algebraMap ℝ (H →L[ℂ] H) c = (c : ℂ) • (1 : H →L[ℂ] H) := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext x; simp [Complex.coe_smul]
  rw [this]
  simp [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]

lemma E150_F_le_one {ρ : H →L[ℂ] H} (hρ : IsDensityOp ρ) {ψ : H} (hψ : ‖ψ‖ = 1) :
    pureFidelity ψ ρ ≤ 1 := by
  have := E150_expect_mono (E150_density_le_one hρ) ψ
  rw [E150_re_inner_one hψ] at this
  exact this

lemma E150_F_nonneg {ρ : H →L[ℂ] H} (hρ : IsDensityOp ρ) (ψ : H) :
    0 ≤ pureFidelity ψ ρ := by
  have := E150_expect_mono (A := 0) hρ.1 ψ
  simpa [pureFidelity] using this

lemma E150_C_lower_pr {ρ : H →L[ℂ] H} (hρ : IsDensityOp ρ) {ψ : H} (hψ : ‖ψ‖ = 1) {s : ℝ}
    (hs : s ∈ Set.Ico (0:ℝ) 1) : pureFidelity ψ ρ ≤ sOverlap ρ (pureState ψ) s := by
  rw [E150_sO_pr hψ hs.2]
  exact E150_expect_mono (E150_le_rpow hρ.1 (E150_density_le_one hρ) hs.1 hs.2.le) ψ

lemma E150_C_upper_pr {ρ : H →L[ℂ] H} (hρ : IsDensityOp ρ) {ψ : H} (hψ : ‖ψ‖ = 1) {s : ℝ}
    (hs : s ∈ Set.Ico (0:ℝ) 1) : sOverlap ρ (pureState ψ) s ≤ pureFidelity ψ ρ + (1 - s) := by
  rw [E150_sO_pr hψ hs.2]
  have := E150_expect_mono (E150_rpow_le hρ.1 (E150_density_le_one hρ) hs.1 hs.2.le) ψ
  rw [E150_expect_exp hψ] at this
  exact this

lemma E150_C_lower_rp {ρ : H →L[ℂ] H} (hρ : IsDensityOp ρ) {ψ : H} (hψ : ‖ψ‖ = 1) {s : ℝ}
    (hs : s ∈ Set.Ico (0:ℝ) 1) : pureFidelity ψ ρ ≤ sOverlap (pureState ψ) ρ s := by
  rcases hs.1.eq_or_lt with h | h
  · subst h; rw [E150_sO_rp0 hρ]; exact E150_F_le_one hρ hψ
  · rw [E150_sO_rp hψ h]
    exact E150_expect_mono (E150_le_rpow hρ.1 (E150_density_le_one hρ) (by linarith [hs.2]) (by linarith)) ψ

lemma E150_C_upper_rp {ρ : H →L[ℂ] H} (hρ : IsDensityOp ρ) {ψ : H} (hψ : ‖ψ‖ = 1) {s : ℝ}
    (hs : s ∈ Set.Ioo (0:ℝ) 1) : sOverlap (pureState ψ) ρ s ≤ pureFidelity ψ ρ + s := by
  rw [E150_sO_rp hψ hs.1]
  have := E150_expect_mono (E150_rpow_le hρ.1 (E150_density_le_one hρ) (t := 1 - s) (by linarith [hs.2]) (by linarith [hs.1])) ψ
  rw [E150_expect_exp hψ] at this
  have e : 1 - (1 - s) = s := by ring
  rw [e] at this
  exact this

lemma E150_C_pp {ψ0 ψ1 : H} (h0 : ‖ψ0‖ = 1) (h1 : ‖ψ1‖ = 1) {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    sOverlap (pureState ψ0) (pureState ψ1) s = (basisOperatorTrace (pureState ψ0 * pureState ψ1)).re ∧
    basisOperatorTrace (pureState ψ0 * pureState ψ1) = ((‖inner ℂ ψ0 ψ1‖ ^ 2 : ℝ) : ℂ) := by
  have e1 : pureState ψ0 ^ s = pureState ψ0 := E150_pure_rpow h0 hs.1
  have e2 : pureState ψ1 ^ (1 - s) = pureState ψ1 := E150_pure_rpow h1 (by linarith [hs.2])
  refine ⟨by unfold sOverlap; rw [e1, e2], ?_⟩
  rw [E150_trace_pure_mul]
  simp only [pureState, InnerProductSpace.rankOne_apply, inner_smul_right]
  rw [← inner_conj_symm ψ1 ψ0 ]
  rw [Complex.conj_mul']
  simp [norm_inner_symm ψ1 ψ0]

lemma E150_fid_pp (ψ0 ψ1 : H) :
    pureFidelity ψ0 (pureState ψ1) = ‖inner ℂ ψ0 ψ1‖ ^ 2 := by
  unfold pureFidelity
  simp only [pureState, InnerProductSpace.rankOne_apply, inner_smul_right]
  rw [← inner_conj_symm ψ1 ψ0 ]
  rw [Complex.conj_mul']
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

end E150d

section E150e
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma E150_elog_mono {F C : ℝ} (h : F ≤ C) : elog F ≤ elog C := by
  unfold elog
  by_cases hF : 0 < F
  · rw [if_pos hF, if_pos (hF.trans_le h)]
    exact_mod_cast Real.log_le_log hF h
  · rw [if_neg hF]; exact bot_le

lemma E150_term_mono {F C : ℝ} (h : F ≤ C) (r s : ℝ) (hs : s < 1) :
    E150term C r s ≤ E150term F r s := by
  unfold E150term
  apply EReal.div_le_div_right_of_nonneg
  · exact_mod_cast (by linarith : (0:ℝ) ≤ 1 - s)
  · exact EReal.sub_le_sub le_rfl (E150_elog_mono h)

lemma E150_qhb_le {ρ0 ρ1 : H →L[ℂ] H} {F : ℝ} (r : ℝ)
    (h : ∀ s ∈ Set.Ico (0:ℝ) 1, F ≤ sOverlap ρ0 ρ1 s) : qhb ρ0 ρ1 r ≤ fidelityBound F r := by
  unfold qhb fidelityBound
  refine iSup₂_le fun s hs => ?_
  exact (E150_term_mono (h s hs) r s hs.2).trans (le_iSup₂ (f := fun s (_ : s ∈ Set.Ico (0:ℝ) 1) => E150term F r s) s hs)

lemma E150_fb_closed (F r : ℝ) : fidelityBound F r = if -elog F ≤ (r : EReal) then -elog F else ⊤ :=
  E150_cf F r _ (Set.Ioo_subset_Ico_self) le_rfl

lemma E150_split (f : ℝ → EReal) :
    (⨆ s ∈ Set.Ico (0:ℝ) 1, f s) = max (f 0) (⨆ s ∈ Set.Ioo (0:ℝ) 1, f s) := by
  apply le_antisymm
  · refine iSup₂_le fun s hs => ?_
    rcases hs.1.eq_or_lt with h | h
    · subst h; exact le_max_left _ _
    · exact le_max_of_le_right (le_iSup₂ (f := fun s (_ : s ∈ Set.Ioo (0:ℝ) 1) => f s) s ⟨h, hs.2⟩)
  · refine max_le ?_ ?_
    · exact le_iSup₂ (f := fun s (_ : s ∈ Set.Ico (0:ℝ) 1) => f s) 0 ⟨le_rfl, one_pos⟩
    · exact iSup₂_mono' fun s hs => ⟨s, ⟨hs.1.le, hs.2⟩, le_rfl⟩

lemma E150_negelog_nonneg {F : ℝ} (hF : F ≤ 1) : 0 ≤ -elog F := by
  unfold elog
  by_cases h0 : 0 < F
  · rw [if_pos h0, ← EReal.coe_neg]
    exact_mod_cast (by linarith [Real.log_nonpos h0.le hF] : (0:ℝ) ≤ -Real.log F)
  · rw [if_neg h0]; simp

lemma E150_C_pp0 {ψ0 ψ1 : H} (h1 : ‖ψ1‖ = 1) :
    sOverlap (pureState ψ0) (pureState ψ1) 0 = 1 := by
  unfold sOverlap
  rw [CFC.rpow_zero _ (E150_pure_nonneg ψ0), sub_zero, CFC.rpow_one _ (E150_pure_nonneg ψ1),
    E150_trace_mul_pure]
  exact E150_re_inner_one h1
  
lemma E150_term_one (r : ℝ) : E150term 1 r 0 = 0 := by
  simp [E150term, elog]

lemma E150_F_pp_le {ψ0 ψ1 : H} (h0 : ‖ψ0‖ = 1) (h1 : ‖ψ1‖ = 1) :
    ‖inner ℂ ψ0 ψ1‖ ^ 2 ≤ 1 := by
  have := norm_inner_le_norm (𝕜 := ℂ) ψ0 ψ1
  rw [h0, h1, one_mul] at this
  nlinarith [norm_nonneg (inner ℂ ψ0 ψ1)]

/-- both pure: the hoeffding supremum over Ioo -/
lemma E150_pp_Ioo {ψ0 ψ1 : H} (h0 : ‖ψ0‖ = 1) (h1 : ‖ψ1‖ = 1) (r : ℝ) :
    (⨆ s ∈ Set.Ioo (0:ℝ) 1, hoeffdingP (pureState ψ0) (pureState ψ1) r s) =
      ⨆ s ∈ Set.Ioo (0:ℝ) 1, E150term (pureFidelity ψ0 (pureState ψ1)) r s := by
  refine iSup_congr fun s => iSup_congr fun hs => ?_
  show E150term (sOverlap (pureState ψ0) (pureState ψ1) s) r s = _
  rw [(E150_C_pp h0 h1 hs).1, (E150_C_pp h0 h1 hs).2, E150_fid_pp,
    Complex.ofReal_re]

lemma E150_pp_main {ψ0 ψ1 : H} (h0 : ‖ψ0‖ = 1) (h1 : ‖ψ1‖ = 1) (r : ℝ) :
    hoeffdingP (pureState ψ0) (pureState ψ1) r 0 = 0 ∧
    (⨆ s ∈ Set.Ioo (0:ℝ) 1, hoeffdingP (pureState ψ0) (pureState ψ1) r s) =
      (if -elog (pureFidelity ψ0 (pureState ψ1)) ≤ (r : EReal)
        then -elog (pureFidelity ψ0 (pureState ψ1)) else ⊤) ∧
    0 ≤ (if -elog (pureFidelity ψ0 (pureState ψ1)) ≤ (r : EReal)
        then -elog (pureFidelity ψ0 (pureState ψ1)) else ⊤) := by
  have hF := E150_F_pp_le h0 h1
  rw [← E150_fid_pp] at hF
  have hV := E150_negelog_nonneg hF
  refine ⟨?_, ?_, ?_⟩
  · show E150term (sOverlap (pureState ψ0) (pureState ψ1) 0) r 0 = 0
    rw [E150_C_pp0 h1]; exact E150_term_one r
  · rw [E150_pp_Ioo h0 h1]
    exact E150_cf _ r _ le_rfl (Set.Ioo_subset_Ico_self)
  · split_ifs
    · exact hV
    · exact le_top

end E150e

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ψ0 ψ1 : H) (hψ0 : ‖ψ0‖ = 1) (hψ1 : ‖ψ1‖ = 1) (r : ℝ) :
    qhb (pureState ψ0) (pureState ψ1) r =
        max (hoeffdingP (pureState ψ0) (pureState ψ1) r 0)
          (⨆ s ∈ Set.Ioo (0 : ℝ) 1, hoeffdingP (pureState ψ0) (pureState ψ1) r s) ∧
      hoeffdingP (pureState ψ0) (pureState ψ1) r 0 = 0 ∧
      qhb (pureState ψ0) (pureState ψ1) r =
        ⨆ s ∈ Set.Ioo (0 : ℝ) 1, hoeffdingP (pureState ψ0) (pureState ψ1) r s ∧
      (⨆ s ∈ Set.Ioo (0 : ℝ) 1, hoeffdingP (pureState ψ0) (pureState ψ1) r s) =
        (⨆ s ∈ Set.Ioo (0 : ℝ) 1, (((-(r * s) : ℝ) : EReal) -
          elog (pureFidelity ψ0 (pureState ψ1))) / ((1 - s : ℝ) : EReal)) ∧
      (⨆ s ∈ Set.Ioo (0 : ℝ) 1, (((-(r * s) : ℝ) : EReal) -
          elog (pureFidelity ψ0 (pureState ψ1))) / ((1 - s : ℝ) : EReal)) =
        if -elog (pureFidelity ψ0 (pureState ψ1)) ≤ (r : EReal)
        then -elog (pureFidelity ψ0 (pureState ψ1)) else ⊤ := by
  obtain ⟨e0, e1, e2⟩ := E150_pp_main hψ0 hψ1 r
  have hsp : qhb (pureState ψ0) (pureState ψ1) r = max (hoeffdingP (pureState ψ0) (pureState ψ1) r 0)
      (⨆ s ∈ Set.Ioo (0:ℝ) 1, hoeffdingP (pureState ψ0) (pureState ψ1) r s) := E150_split _
  have hq : qhb (pureState ψ0) (pureState ψ1) r =
      ⨆ s ∈ Set.Ioo (0 : ℝ) 1, hoeffdingP (pureState ψ0) (pureState ψ1) r s := by
    rw [hsp, e0, e1]; exact max_eq_right e2
  refine ⟨hsp, e0, hq, E150_pp_Ioo hψ0 hψ1 r, ?_⟩
  exact E150_cf _ r _ le_rfl (Set.Ioo_subset_Ico_self)

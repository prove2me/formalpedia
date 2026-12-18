-- Prove2me | solution 1 for AgainstProb.lemma_B_10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:45:53.629589+00:00
-- url     : https://prove2.me/submissions/0a041463-4959-4f3c-90d7-fe93434e1d43

import Mathlib
import Definitions.hex_0c.hex_98.Def_AgainstProb_Decoding

open QAlgorithms.Papers.Independent.Next46.P02 Filter Topology MeasureTheory
open scoped ENNReal InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace LemB10Aux

open AgainstProb ContinuousLinearMap InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma hilbertPositiveSqrt_eq' (A B : H →L[ℂ] H) (hB : B.IsPositive) (hBB : B.comp B = A) :
    hilbertPositiveSqrt A = B := by
  unfold hilbertPositiveSqrt
  have h2 : CFC.sqrt A = B :=
    CFC.sqrt_unique (by rw [mul_def, hBB]) ((nonneg_iff_isPositive B).2 hB)
  by_cases hA : A = 0
  · rw [if_pos hA]
    rw [hA, CFC.sqrt_zero] at h2
    exact h2
  · rw [if_neg hA]
    have hex : ∃ B : H →L[ℂ] H, B.IsPositive ∧ B.comp B = A := ⟨B, hB, hBB⟩
    rw [dif_pos hex]
    have hc := Classical.choose_spec hex
    have h1 : CFC.sqrt A = Classical.choose hex :=
      CFC.sqrt_unique (by rw [mul_def, hc.2]) ((nonneg_iff_isPositive _).2 hc.1)
    rw [← h1, h2]

lemma im_inner_self_of_sa (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (x : H) :
    (⟪x, A x⟫_ℂ).im = 0 := by
  have hAa : adjoint A = A := isSelfAdjoint_iff'.1 hA
  have h1 : ⟪x, A x⟫_ℂ = (starRingEnd ℂ) ⟪x, A x⟫_ℂ := by
    rw [inner_conj_symm, ← adjoint_inner_left, hAa]
  exact Complex.conj_eq_iff_im.1 h1.symm

/-- For a density operator, the diagonal of `ρ` in the reference basis has real sum `1`. -/
lemma hasSum_re_diag (ρ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) :
    HasSum (fun i => RCLike.re (basisDiagonal referenceBasis ρ i)) 1 := by
  obtain ⟨hpos, htc, htr⟩ := hρ
  have hP : ρ.IsPositive := (nonneg_iff_isPositive ρ).1 hpos
  have hmod : hilbertOperatorModulus ρ = ρ := by
    unfold hilbertOperatorModulus
    apply hilbertPositiveSqrt_eq' _ ρ hP
    have : adjoint ρ = ρ := (isSelfAdjoint_iff'.1 hP.isSelfAdjoint)
    rw [this]
  unfold IsModulusTraceClass at htc
  rw [hmod] at htc
  have hre : ∀ i, ((RCLike.re (basisDiagonal referenceBasis ρ i) : ℝ) : ℂ) =
      basisDiagonal referenceBasis ρ i := by
    intro i
    apply Complex.ext
    · simp
    · simp only [Complex.ofReal_im]
      exact (im_inner_self_of_sa ρ hP.isSelfAdjoint _).symm
  have hs : Summable (fun i => basisDiagonal referenceBasis ρ i) := by
    have := (Complex.summable_ofReal).2 htc
    simpa only [hre] using this
  have h1 : (∑' i, basisDiagonal referenceBasis ρ i) = 1 := htr
  have h2 : ((∑' i, RCLike.re (basisDiagonal referenceBasis ρ i) : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_tsum]; simp only [hre]; exact h1
  have h3 : (∑' i, RCLike.re (basisDiagonal referenceBasis ρ i)) = 1 := by exact_mod_cast h2
  rw [← h3]
  exact htc.hasSum

/-- The square root `R` of a density operator is a contraction: `‖R x‖ ≤ ‖x‖`. -/
lemma norm_sqrt_apply_le (ρ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) (x : H) :
    ‖CFC.sqrt ρ x‖ ≤ ‖x‖ := by
  set R := CFC.sqrt ρ with hR
  have hpos : 0 ≤ ρ := hρ.1
  have hRR : R * R = ρ := CFC.sqrt_mul_sqrt_self ρ hpos
  have hRpos : R.IsPositive := (nonneg_iff_isPositive R).1 (CFC.sqrt_nonneg ρ)
  have hRa : adjoint R = R := isSelfAdjoint_iff'.1 hRpos.isSelfAdjoint
  set b := (referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) with hb
  -- `‖R b_i‖² = Re ⟨b_i, ρ b_i⟩`
  have hdiag : ∀ i, ‖R (b i)‖ ^ 2 = RCLike.re (basisDiagonal referenceBasis ρ i) := by
    intro i
    rw [basisDiagonal, ← hRR, ContinuousLinearMap.mul_apply, ← adjoint_inner_left, hRa,
      inner_self_eq_norm_sq_to_K]
    first
      | (rw [← RCLike.ofReal_pow, RCLike.ofReal_re])
      | (norm_cast)
      | (simp [hb])
  have hsumR : HasSum (fun i => ‖R (b i)‖ ^ 2) 1 := by
    simp only [hdiag]; exact hasSum_re_diag ρ hρ
  -- Parseval for `x`
  have hsumx : HasSum (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
    have h := b.hasSum_inner_mul_inner x x
    have h' := h.mapL Complex.reCLM
    have e : ∀ i, Complex.reCLM (⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ) = ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
      intro i
      rw [← inner_conj_symm, Complex.reCLM_apply, Complex.conj_mul']
      norm_cast
    simp only [e] at h'
    convert h' using 1
    simp only [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
    norm_cast
  -- expansion of `R x`
  have hexp : HasSum (fun i => ⟪b i, x⟫_ℂ • R (b i)) (R x) := by
    have h := (b.hasSum_repr x).mapL R
    simpa [HilbertBasis.repr_apply_apply, map_smul] using h
  by_cases hx : x = 0
  · simp [hx]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  set t : ℝ := 1 / ‖x‖ with ht
  have htpos : 0 < t := by positivity
  have hbound : ∀ i, ‖⟪b i, x⟫_ℂ • R (b i)‖ ≤
      (t * ‖⟪b i, x⟫_ℂ‖ ^ 2 + ‖R (b i)‖ ^ 2 / t) / 2 := by
    intro i
    rw [norm_smul]
    set a := ‖⟪b i, x⟫_ℂ‖
    set c := ‖R (b i)‖
    have h1 : 0 ≤ (t * a - c) ^ 2 / t := by positivity
    have h2 : t * a ^ 2 + c ^ 2 / t - 2 * (a * c) = (t * a - c) ^ 2 / t := by
      field_simp; ring
    linarith
  have hsumB : HasSum (fun i => (t * ‖⟪b i, x⟫_ℂ‖ ^ 2 + ‖R (b i)‖ ^ 2 / t) / 2)
      ((t * ‖x‖ ^ 2 + 1 / t) / 2) :=
    ((hsumx.mul_left t).add (hsumR.div_const t)).div_const 2
  have hsummable : Summable (fun i => ‖⟪b i, x⟫_ℂ • R (b i)‖) :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) hbound hsumB.summable
  have hle : ‖R x‖ ≤ (t * ‖x‖ ^ 2 + 1 / t) / 2 := by
    rw [← hexp.tsum_eq]
    refine (norm_tsum_le_tsum_norm hsummable).trans ?_
    rw [← hsumB.tsum_eq]
    exact hsummable.tsum_le_tsum hbound hsumB.summable
  have : (t * ‖x‖ ^ 2 + 1 / t) / 2 = ‖x‖ := by
    rw [ht]; field_simp; ring
  linarith

section Proj

lemma exists_orthonormal_seq (hinf : ¬ FiniteDimensional ℂ H) : ∃ e : ℕ → H, Orthonormal ℂ e := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  have hw : Infinite w := by
    by_contra hfin
    have : Finite w := not_infinite_iff_finite.1 hfin
    haveI := Fintype.ofFinite w
    exact hinf (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  exact ⟨fun k => b (Infinite.natEmbedding w k),
    b.orthonormal.comp _ (Infinite.natEmbedding w).injective⟩

variable (e : ℕ → H)

/-- `Π_d = Σ_{j<d} |e_j⟩⟨e_j|`. -/
def Pd (d : ℕ) : H →L[ℂ] H := ∑ j : Fin d, rankOne ℂ (e j) (e j)

lemma Pd_apply (d : ℕ) (x : H) : Pd e d x = ∑ j : Fin d, ⟪e j, x⟫_ℂ • e j := by
  simp [Pd, rankOne_apply]

variable {e}

lemma inner_e (he : Orthonormal ℂ e) (j k : ℕ) : ⟪e j, e k⟫_ℂ = if j = k then 1 else 0 :=
  orthonormal_iff_ite.1 he j k

lemma Pd_apply_e (he : Orthonormal ℂ e) (d : ℕ) (k : Fin d) : Pd e d (e k) = e k := by
  rw [Pd_apply]
  simp only [inner_e he, Fin.val_inj, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

lemma Pd_adjoint (d : ℕ) : adjoint (Pd e d) = Pd e d := by
  simp [Pd, map_sum, adjoint_rankOne]

lemma Pd_mul_self (he : Orthonormal ℂ e) (d : ℕ) : Pd e d * Pd e d = Pd e d := by
  ext x
  rw [ContinuousLinearMap.mul_apply, Pd_apply e d x, map_sum]
  simp only [map_smul, Pd_apply_e he]

lemma Pd_isStarProjection (he : Orthonormal ℂ e) (d : ℕ) : IsStarProjection (Pd e d) :=
  ⟨Pd_mul_self he d, isSelfAdjoint_iff'.2 (Pd_adjoint d)⟩

lemma range_Pd (he : Orthonormal ℂ e) (d : ℕ) :
    LinearMap.range (Pd e d : H →ₗ[ℂ] H) = Submodule.span ℂ (Set.range (fun j : Fin d => e j)) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    simp only [ContinuousLinearMap.coe_coe]
    rw [Pd_apply]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, rfl⟩))
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨e j, by simp only [ContinuousLinearMap.coe_coe]; exact Pd_apply_e he d j⟩

lemma finrank_range_Pd (he : Orthonormal ℂ e) (d : ℕ) :
    Module.finrank ℂ (LinearMap.range (Pd e d : H →ₗ[ℂ] H)) = d := by
  rw [range_Pd he]
  have hli : LinearIndependent ℂ (fun j : Fin d => e j) :=
    (he.comp _ Fin.val_injective).linearIndependent
  rw [finrank_span_eq_card hli, Fintype.card_fin]

lemma finiteDimensional_range_Pd (he : Orthonormal ℂ e) (d : ℕ) :
    FiniteDimensional ℂ (LinearMap.range (Pd e d : H →ₗ[ℂ] H)) := by
  rw [range_Pd he]
  exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

lemma range_Pd_mono (he : Orthonormal ℂ e) {d d' : ℕ} (h : d ≤ d') :
    LinearMap.range (Pd e d : H →ₗ[ℂ] H) ≤ LinearMap.range (Pd e d' : H →ₗ[ℂ] H) := by
  rw [range_Pd he, range_Pd he]
  apply Submodule.span_mono
  rintro _ ⟨j, rfl⟩
  exact ⟨Fin.castLE h j, rfl⟩

lemma nested_Pd (he : Orthonormal ℂ e) : IsNestedProjFamily (fun n => Pd e (2 ^ n)) := by
  refine ⟨fun n => Pd_isStarProjection he _, fun n => range_Pd_mono he ?_, fun n =>
    ⟨finiteDimensional_range_Pd he _, by rw [finrank_range_Pd he]⟩⟩
  exact Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)

end Proj

section POVMBasics

lemma eff_isPos (N : POVM H) (F : Set N.Ω) : (N.eff F).IsPositive :=
  (nonneg_iff_isPositive _).1 (N.eff_nonneg F)

lemma eff_sa (N : POVM H) (F : Set N.Ω) : IsSelfAdjoint (N.eff F) :=
  (eff_isPos N F).isSelfAdjoint

lemma re_inner_eff_nonneg (N : POVM H) (F : Set N.Ω) (x : H) :
    0 ≤ RCLike.re ⟪x, N.eff F x⟫_ℂ :=
  (eff_isPos N F).re_inner_nonneg_right x

lemma re_inner_eff_union (N : POVM H) {F G : Set N.Ω} (hF : MeasurableSet F)
    (hG : MeasurableSet G) (hd : Disjoint F G) (x : H) :
    RCLike.re ⟪x, N.eff (F ∪ G) x⟫_ℂ =
      RCLike.re ⟪x, N.eff F x⟫_ℂ + RCLike.re ⟪x, N.eff G x⟫_ℂ := by
  obtain ⟨μ, hμ⟩ := N.sigma_additive x
  have h := measure_union hd hG (μ := μ)
  rw [hμ _ (hF.union hG), hμ _ hF, hμ _ hG] at h
  have h1 := re_inner_eff_nonneg N F x
  have h2 := re_inner_eff_nonneg N G x
  have h0 := re_inner_eff_nonneg N (F ∪ G) x
  rw [← ENNReal.ofReal_add h1 h2] at h
  exact (ENNReal.ofReal_eq_ofReal_iff h0 (add_nonneg h1 h2)).1 h

lemma re_inner_comm' (A : H →L[ℂ] H) (x : H) :
    RCLike.re ⟪A x, x⟫_ℂ = RCLike.re ⟪x, A x⟫_ℂ := by
  have h := inner_conj_symm (𝕜 := ℂ) (A x) x
  rw [← h]
  simp only [RCLike.re_to_complex, Complex.conj_re]

lemma eq_of_re_inner_eq {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (h : ∀ x, RCLike.re ⟪x, A x⟫_ℂ = RCLike.re ⟪x, B x⟫_ℂ) : A = B := by
  apply le_antisymm
  · rw [ContinuousLinearMap.le_def]
    refine ⟨(hB.sub hA).isSymmetric, fun x => ?_⟩
    rw [reApplyInnerSelf_apply, re_inner_comm', sub_apply, inner_sub_right, map_sub, h x]
    simp
  · rw [ContinuousLinearMap.le_def]
    refine ⟨(hA.sub hB).isSymmetric, fun x => ?_⟩
    rw [reApplyInnerSelf_apply, re_inner_comm', sub_apply, inner_sub_right, map_sub, h x]
    simp

lemma eff_union (N : POVM H) {F G : Set N.Ω} (hF : MeasurableSet F)
    (hG : MeasurableSet G) (hd : Disjoint F G) :
    N.eff (F ∪ G) = N.eff F + N.eff G := by
  apply eq_of_re_inner_eq (eff_sa N _) ((eff_sa N F).add (eff_sa N G))
  intro x
  rw [re_inner_eff_union N hF hG hd x, add_apply, inner_add_right, map_add]

lemma eff_empty (N : POVM H) : N.eff ∅ = 0 := by
  have h := eff_union N MeasurableSet.empty MeasurableSet.empty (Set.disjoint_empty ∅)
  rw [Set.empty_union] at h
  have : N.eff ∅ + N.eff ∅ = N.eff ∅ + 0 := by rw [← h, add_zero]
  exact add_left_cancel this

lemma eff_finset_union (N : POVM H) {ι : Type*} (s : Finset ι) (F : ι → Set N.Ω)
    (hF : ∀ i ∈ s, MeasurableSet (F i)) (hd : (↑s : Set ι).PairwiseDisjoint F) :
    N.eff (⋃ i ∈ s, F i) = ∑ i ∈ s, N.eff (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eff_empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hF' : ∀ i ∈ s, MeasurableSet (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hd' : (↑s : Set ι).PairwiseDisjoint F :=
      hd.subset (by intro x hx; exact Finset.mem_insert_of_mem hx)
    rw [← ih hF' hd']
    apply eff_union N (hF a (Finset.mem_insert_self a s))
      (Finset.measurableSet_biUnion s (fun i hi => hF' i hi))
    rw [Set.disjoint_iUnion₂_right]
    intro i hi
    exact hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
      (fun h => ha (h ▸ hi))

lemma eff_add_compl (N : POVM H) {F : Set N.Ω} (hF : MeasurableSet F) :
    N.eff F + N.eff Fᶜ = 1 := by
  rw [← eff_union N hF hF.compl disjoint_compl_right, Set.union_compl_self, N.eff_univ]


lemma re_inner_eff_le (N : POVM H) (F : Set N.Ω) (x : H) :
    RCLike.re ⟪x, N.eff F x⟫_ℂ ≤ ‖x‖ ^ 2 := by
  by_cases hF : MeasurableSet F
  · have h := eff_add_compl N hF
    have h2 := re_inner_eff_nonneg N Fᶜ x
    have h3 : RCLike.re ⟪x, N.eff F x⟫_ℂ + RCLike.re ⟪x, N.eff Fᶜ x⟫_ℂ = ‖x‖ ^ 2 := by
      rw [← map_add, ← inner_add_right, ← ContinuousLinearMap.add_apply, h,
        ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K]
      first
        | (rw [← RCLike.ofReal_pow, RCLike.ofReal_re])
        | (norm_cast)
        | simp
    linarith
  · rw [N.eff_nonmeas F hF]; simp

end POVMBasics

section Decomp

variable {e : ℕ → H}

/-- Decomposition of a compressed effect `X = Π Y Π` (`0 ≤ Y ≤ 1`) as
`X = Σ_j |S e_j⟩⟨S e_j|` with `S = √X`. -/
lemma decomp (he : Orthonormal ℂ e) (d : ℕ) (Y : H →L[ℂ] H) (hY : 0 ≤ Y)
    (hY1 : ∀ x, RCLike.re ⟪x, Y x⟫_ℂ ≤ ‖x‖ ^ 2) :
    Pd e d * Y * Pd e d = ∑ j : Fin d,
        rankOne ℂ (CFC.sqrt (Pd e d * Y * Pd e d) (e j))
          (CFC.sqrt (Pd e d * Y * Pd e d) (e j)) ∧
      (∀ j : Fin d, Pd e d (CFC.sqrt (Pd e d * Y * Pd e d) (e j)) =
        CFC.sqrt (Pd e d * Y * Pd e d) (e j)) ∧
      (∀ j : Fin d, ‖CFC.sqrt (Pd e d * Y * Pd e d) (e j)‖ ≤ 1) := by
  set P := Pd e d with hPdef
  set X := P * Y * P with hXdef
  have hPa : adjoint P = P := Pd_adjoint d
  have hPP : P * P = P := Pd_mul_self he d
  have hXpos : X.IsPositive := by
    have h := ((nonneg_iff_isPositive Y).1 hY).adjoint_conj P
    rw [hPa] at h
    simpa [hXdef, mul_def, ContinuousLinearMap.comp_assoc] using h
  set S := CFC.sqrt X with hSdef
  have hSpos : S.IsPositive := (nonneg_iff_isPositive S).1 (CFC.sqrt_nonneg X)
  have hSa : adjoint S = S := isSelfAdjoint_iff'.1 hSpos.isSelfAdjoint
  have hSS : S * S = X := CFC.sqrt_mul_sqrt_self X ((nonneg_iff_isPositive X).2 hXpos)
  -- `S` vanishes off the range of `P`
  have hSP : S * P = S := by
    ext x
    have hz : X (x - P x) = 0 := by
      rw [hXdef, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, map_sub,
        ← ContinuousLinearMap.mul_apply P P x, hPP, sub_self, map_zero, map_zero]
    have h0 : S (x - P x) = 0 := by
      have h1 : ⟪S (x - P x), S (x - P x)⟫_ℂ = 0 := by
        have := adjoint_inner_right S (x - P x) (S (x - P x))
        rw [hSa] at this
        rw [← this, ← ContinuousLinearMap.mul_apply S S, hSS, hz, inner_zero_right]
      exact inner_self_eq_zero.1 h1
    rw [ContinuousLinearMap.mul_apply]
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  have hPS : P * S = S := by
    have h := congrArg adjoint hSP
    rw [mul_def, adjoint_comp, hSa, hPa, ← mul_def] at h
    exact h
  have hSe : ∀ (j : Fin d) (x : H), ⟪S (e j), x⟫_ℂ = ⟪e j, S x⟫_ℂ := by
    intro j x; rw [← adjoint_inner_left, hSa]
  refine ⟨?_, ?_, ?_⟩
  · ext x
    calc X x = S (S x) := by rw [← hSS]; rfl
      _ = S (P (S x)) := by rw [← ContinuousLinearMap.mul_apply S P, hSP]
      _ = ∑ j : Fin d, ⟪e j, S x⟫_ℂ • S (e j) := by
          rw [hPdef, Pd_apply, map_sum]; simp only [map_smul]
      _ = ∑ j : Fin d, ⟪S (e j), x⟫_ℂ • S (e j) := by simp only [hSe]
      _ = (∑ j : Fin d, rankOne ℂ (S (e j)) (S (e j))) x := by
          simp [rankOne_apply]
  · intro j
    rw [← ContinuousLinearMap.mul_apply P S, hPS]
  · intro j
    have h1 : ‖S (e j)‖ ^ 2 = RCLike.re ⟪e j, Y (e j)⟫_ℂ := by
      have h2 : ⟪S (e j), S (e j)⟫_ℂ = ⟪e j, Y (e j)⟫_ℂ := by
        rw [hSe, ← ContinuousLinearMap.mul_apply S S, hSS, hXdef,
          ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, hPdef, Pd_apply_e he,
          ← adjoint_inner_left, Pd_adjoint, Pd_apply_e he]
      rw [← h2, inner_self_eq_norm_sq_to_K]
      first
        | (rw [← RCLike.ofReal_pow, RCLike.ofReal_re])
        | (norm_cast)
        | simp
    have h3 := hY1 (e j)
    rw [he.1 j, one_pow] at h3
    have h4 : ‖S (e j)‖ ^ 2 ≤ 1 := by linarith
    nlinarith [norm_nonneg (S (e j))]

end Decomp

section Grid

attribute [local instance] Classical.propDecidable

/-- The grid `{(a + b i)/K : a, b ∈ ℤ, |a|, |b| ≤ K}`. -/
def gridC (K : ℕ) : Finset ℂ :=
  ((Finset.Icc (-(K : ℤ)) K) ×ˢ (Finset.Icc (-(K : ℤ)) K)).image
    (fun ab => ((ab.1 : ℂ) + (ab.2 : ℂ) * Complex.I) / K)

lemma card_gridC_le (K : ℕ) : (gridC K).card ≤ (2 * K + 1) ^ 2 := by
  refine (Finset.card_image_le).trans (le_of_eq ?_)
  rw [Finset.card_product, Int.card_Icc, sq]
  have : ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
  rw [this]

/-- Rounding to the grid. -/
def rnd (K : ℕ) (c : ℂ) : ℂ :=
  ((round ((K : ℝ) * c.re) : ℤ) + (round ((K : ℝ) * c.im) : ℤ) * Complex.I) / K

lemma abs_round_le (K : ℕ) (x : ℝ) (hx : |x| ≤ K) : |round x| ≤ (K : ℤ) := by
  have h := abs_sub_round x
  rw [abs_le] at hx h ⊢
  constructor
  · have h1 : ((-(K : ℤ) : ℤ) : ℝ) - 1 < (round x : ℝ) := by push_cast; linarith
    have h2 : -(K : ℤ) - 1 < round x := by exact_mod_cast h1
    omega
  · have h1 : (round x : ℝ) < ((K : ℤ) : ℝ) + 1 := by push_cast; linarith
    have h2 : round x < (K : ℤ) + 1 := by exact_mod_cast h1
    omega

lemma rnd_mem (K : ℕ) (c : ℂ) (hc : ‖c‖ ≤ 1) : rnd K c ∈ gridC K := by
  unfold rnd gridC
  refine Finset.mem_image.2 ⟨(round ((K : ℝ) * c.re), round ((K : ℝ) * c.im)), ?_, rfl⟩
  have hre : |(K : ℝ) * c.re| ≤ K := by
    rw [abs_mul, Nat.abs_cast]
    have := Complex.abs_re_le_norm c
    nlinarith [Nat.cast_nonneg (α := ℝ) K, abs_nonneg c.re]
  have him : |(K : ℝ) * c.im| ≤ K := by
    rw [abs_mul, Nat.abs_cast]
    have := Complex.abs_im_le_norm c
    nlinarith [Nat.cast_nonneg (α := ℝ) K, abs_nonneg c.im]
  have h1 := abs_le.1 (abs_round_le K _ hre)
  have h2 := abs_le.1 (abs_round_le K _ him)
  simp only [Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨h1.1, h1.2⟩, ⟨h2.1, h2.2⟩⟩

lemma norm_sub_rnd_sq (K : ℕ) (hK : 0 < K) (c : ℂ) :
    ‖c - rnd K c‖ ^ 2 ≤ 1 / (2 * (K : ℝ) ^ 2) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hre : (c - rnd K c).re = ((K : ℝ) * c.re - round ((K : ℝ) * c.re)) / K := by
    simp [rnd, Complex.div_re, Complex.normSq] <;> field_simp <;> ring
  have him : (c - rnd K c).im = ((K : ℝ) * c.im - round ((K : ℝ) * c.im)) / K := by
    simp [rnd, Complex.div_im, Complex.normSq] <;> field_simp <;> ring
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  have a1 := abs_sub_round ((K : ℝ) * c.re)
  have a2 := abs_sub_round ((K : ℝ) * c.im)
  have b1 : ((K : ℝ) * c.re - round ((K : ℝ) * c.re)) ^ 2 ≤ 1 / 4 := by
    have := sq_abs ((K : ℝ) * c.re - round ((K : ℝ) * c.re))
    nlinarith [abs_nonneg ((K : ℝ) * c.re - round ((K : ℝ) * c.re))]
  have b2 : ((K : ℝ) * c.im - round ((K : ℝ) * c.im)) ^ 2 ≤ 1 / 4 := by
    have := sq_abs ((K : ℝ) * c.im - round ((K : ℝ) * c.im))
    nlinarith [abs_nonneg ((K : ℝ) * c.im - round ((K : ℝ) * c.im))]
  rw [div_mul_div_comm, div_mul_div_comm, ← add_div, div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [sq_nonneg (K : ℝ)]

variable {e : ℕ → H}

lemma norm_sq_sum_fin (he : Orthonormal ℂ e) (d : ℕ) (a : Fin d → ℂ) :
    ‖∑ l : Fin d, a l • e l‖ ^ 2 = ∑ l : Fin d, ‖a l‖ ^ 2 := by
  have he' : Orthonormal ℂ (fun l : Fin d => e l) := he.comp _ Fin.val_injective
  rw [@norm_sq_eq_re_inner ℂ, sum_inner]
  simp only [inner_smul_left, he'.inner_right_fintype, map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Complex.conj_mul']
  norm_cast

/-- Grid vectors `Σ_{l<d} c_l e_l`, `c_l ∈ gridC K`. -/
def gridV (e : ℕ → H) (d K : ℕ) : Finset H :=
  (Fintype.piFinset (fun _ : Fin d => gridC K)).image (fun c => ∑ l : Fin d, c l • e l)

lemma card_gridV_le (e : ℕ → H) (d K : ℕ) : (gridV e d K).card ≤ (2 * K + 1) ^ (2 * d) := by
  refine (Finset.card_image_le).trans ?_
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
  exact Nat.pow_le_pow_left (card_gridC_le K) d

lemma exists_grid_approx (he : Orthonormal ℂ e) (d K : ℕ) (hK : 0 < K) (v : H)
    (hv : Pd e d v = v) (hv1 : ‖v‖ ≤ 1) :
    ∃ g ∈ gridV e d K, ‖v - g‖ ^ 2 ≤ d / (2 * (K : ℝ) ^ 2) := by
  set c : Fin d → ℂ := fun l => ⟪e l, v⟫_ℂ with hc
  refine ⟨∑ l : Fin d, rnd K (c l) • e l, ?_, ?_⟩
  · refine Finset.mem_image.2 ⟨fun l => rnd K (c l), ?_, rfl⟩
    rw [Fintype.mem_piFinset]
    intro l
    apply rnd_mem
    calc ‖c l‖ ≤ ‖e l‖ * ‖v‖ := norm_inner_le_norm _ _
      _ ≤ 1 := by rw [he.1 l, one_mul]; exact hv1
  · have hv' : v = ∑ l : Fin d, c l • e l := by
      conv_lhs => rw [← hv]
      rw [Pd_apply]
    have hdiff : v - ∑ l : Fin d, rnd K (c l) • e l = ∑ l : Fin d, (c l - rnd K (c l)) • e l := by
      conv_lhs => rw [hv']
      rw [← Finset.sum_sub_distrib]
      simp only [sub_smul]
    rw [hdiff, norm_sq_sum_fin he]
    calc ∑ l : Fin d, ‖c l - rnd K (c l)‖ ^ 2 ≤ ∑ _l : Fin d, 1 / (2 * (K : ℝ) ^ 2) :=
          Finset.sum_le_sum (fun l _ => norm_sub_rnd_sq K hK _)
      _ = d / (2 * (K : ℝ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Grid

section Decode

attribute [local instance] Classical.propDecidable

lemma hasSum_rankOne_mul (ρ : H →L[ℂ] H) (u w : H) :
    HasSum (fun i => basisDiagonal referenceBasis (rankOne ℂ u w * ρ) i)
      ⟪adjoint ρ w, u⟫_ℂ := by
  have h := (referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H).hasSum_inner_mul_inner
    (adjoint ρ w) u
  refine h.congr_fun (fun i => ?_)
  simp only [basisDiagonal, ContinuousLinearMap.mul_apply, rankOne_apply, inner_smul_right,
    adjoint_inner_left]

lemma inner_adj_eq (ρ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) (u : H) :
    ⟪adjoint ρ u, u⟫_ℂ = ((‖CFC.sqrt ρ u‖ ^ 2 : ℝ) : ℂ) := by
  have hP : ρ.IsPositive := (nonneg_iff_isPositive ρ).1 hρ.1
  have hρa : adjoint ρ = ρ := isSelfAdjoint_iff'.1 hP.isSelfAdjoint
  set R := CFC.sqrt ρ
  have hRR : R * R = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.1
  have hRa : adjoint R = R :=
    isSelfAdjoint_iff'.1 ((nonneg_iff_isPositive R).1 (CFC.sqrt_nonneg ρ)).isSelfAdjoint
  have h1 := adjoint_inner_right R (R u) u
  rw [hRa] at h1
  rw [hρa, ← hRR, ContinuousLinearMap.mul_apply, ← h1, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

lemma tr_sum_rankOne_mul (ρ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) {ι : Type*}
    (s : Finset ι) (v : ι → H) :
    tr ((∑ j ∈ s, rankOne ℂ (v j) (v j)) * ρ) = ∑ j ∈ s, ‖CFC.sqrt ρ (v j)‖ ^ 2 := by
  have h := hasSum_sum (s := s) (fun j _ => hasSum_rankOne_mul ρ (v j) (v j))
  have h' : HasSum (fun i => basisDiagonal referenceBasis ((∑ j ∈ s, rankOne ℂ (v j) (v j)) * ρ) i)
      (∑ j ∈ s, ⟪adjoint ρ (v j), v j⟫_ℂ) := by
    refine h.congr_fun (fun i => ?_)
    simp only [basisDiagonal, Finset.sum_mul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      inner_sum]
  unfold tr basisOperatorTrace
  rw [h'.tsum_eq]
  simp only [inner_adj_eq ρ hρ]
  rw [Complex.re_sum]
  simp only [Complex.ofReal_re]

lemma tr_rankOne_mul (ρ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) (u : H) :
    tr (rankOne ℂ u u * ρ) = ‖CFC.sqrt ρ u‖ ^ 2 := by
  have h := tr_sum_rankOne_mul ρ hρ ({()} : Finset Unit) (fun _ => u)
  simpa using h

lemma sq_diff_le (ρ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) (v g : H)
    (hv : ‖v‖ ≤ 1) (hη : ‖v - g‖ ≤ 1) :
    |‖CFC.sqrt ρ v‖ ^ 2 - ‖CFC.sqrt ρ g‖ ^ 2| ≤ 3 * ‖v - g‖ := by
  set R := CFC.sqrt ρ
  have h1 : |‖R v‖ - ‖R g‖| ≤ ‖v - g‖ := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← map_sub]
    exact norm_sqrt_apply_le ρ hρ _
  have h2 : ‖R v‖ + ‖R g‖ ≤ 3 := by
    have a := norm_sqrt_apply_le ρ hρ v
    have b := norm_sqrt_apply_le ρ hρ g
    have c : ‖g‖ ≤ ‖v‖ + ‖v - g‖ := by
      have := norm_sub_norm_le v g
      have := norm_sub_rev v g
      linarith [norm_le_insert' g v]
    linarith
  have e : ‖R v‖ ^ 2 - ‖R g‖ ^ 2 = (‖R v‖ - ‖R g‖) * (‖R v‖ + ‖R g‖) := by ring
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖R v‖ + ‖R g‖)]
  calc |‖R v‖ - ‖R g‖| * (‖R v‖ + ‖R g‖) ≤ ‖v - g‖ * 3 :=
        mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
    _ = 3 * ‖v - g‖ := by ring

variable {e : ℕ → H}

/-- Grid approximation of a vector of the range of `Π_d` in the unit ball. -/
def gapprox (he : Orthonormal ℂ e) (d K : ℕ) (hK : 0 < K) (v : H) : H :=
  if h : Pd e d v = v ∧ ‖v‖ ≤ 1 then Classical.choose (exists_grid_approx he d K hK v h.1 h.2)
  else 0

lemma gapprox_spec (he : Orthonormal ℂ e) (d K : ℕ) (hK : 0 < K) (v : H)
    (h : Pd e d v = v ∧ ‖v‖ ≤ 1) :
    gapprox he d K hK v ∈ gridV e d K ∧
      ‖v - gapprox he d K hK v‖ ^ 2 ≤ d / (2 * (K : ℝ) ^ 2) := by
  unfold gapprox
  rw [dif_pos h]
  exact Classical.choose_spec (exists_grid_approx he d K hK v h.1 h.2)

/-- `S_Y = √(Π Y Π)`. -/
def sqX (e : ℕ → H) (d : ℕ) (Y : H →L[ℂ] H) : H →L[ℂ] H := CFC.sqrt (Pd e d * Y * Pd e d)

/-- The decoding coefficients: weight one on each grid rank-one operator. -/
def coef (he : Orthonormal ℂ e) (d K : ℕ) (hK : 0 < K) (Y : H →L[ℂ] H) :
    (H →L[ℂ] H) →₀ ℝ :=
  ∑ j : Fin d, Finsupp.single (rankOne ℂ (gapprox he d K hK (sqX e d Y (e j)))
    (gapprox he d K hK (sqX e d Y (e j)))) 1

/-- The finite set `O` of grid rank-one operators. -/
def Ogrid (e : ℕ → H) (d K : ℕ) : Set (H →L[ℂ] H) :=
  ↑((gridV e d K).image (fun g => rankOne ℂ g g))

/-- `X = Π Y Π` for some effect `0 ≤ Y ≤ 1`. -/
def Good (e : ℕ → H) (d : ℕ) (X : H →L[ℂ] H) : Prop :=
  ∃ Y : H →L[ℂ] H, 0 ≤ Y ∧ (∀ x, RCLike.re ⟪x, Y x⟫_ℂ ≤ ‖x‖ ^ 2) ∧ X = Pd e d * Y * Pd e d

lemma coef_nonneg (he : Orthonormal ℂ e) (d K : ℕ) (hK : 0 < K) (Y : H →L[ℂ] H)
    (E : H →L[ℂ] H) : 0 ≤ coef he d K hK Y E := by
  unfold coef
  rw [Finsupp.coe_finset_sum, Finset.sum_apply]
  exact Finset.sum_nonneg (fun j _ => by
    rw [Finsupp.single_apply]; split_ifs <;> norm_num)

lemma vec_good (he : Orthonormal ℂ e) (d : ℕ) (Y : H →L[ℂ] H) (hY : 0 ≤ Y)
    (hY1 : ∀ x, RCLike.re ⟪x, Y x⟫_ℂ ≤ ‖x‖ ^ 2) (j : Fin d) :
    Pd e d (sqX e d Y (e j)) = sqX e d Y (e j) ∧ ‖sqX e d Y (e j)‖ ≤ 1 :=
  ⟨(decomp he d Y hY hY1).2.1 j, (decomp he d Y hY hY1).2.2 j⟩

lemma coef_support (he : Orthonormal ℂ e) (d K : ℕ) (hK : 0 < K) (Y : H →L[ℂ] H) (hY : 0 ≤ Y)
    (hY1 : ∀ x, RCLike.re ⟪x, Y x⟫_ℂ ≤ ‖x‖ ^ 2) :
    ↑(coef he d K hK Y).support ⊆ Ogrid e d K := by
  intro E hE
  have h := Finsupp.support_finsetSum (s := (Finset.univ : Finset (Fin d)))
    (f := fun j => Finsupp.single (rankOne ℂ (gapprox he d K hK (sqX e d Y (e j)))
      (gapprox he d K hK (sqX e d Y (e j)))) (1 : ℝ)) (Finset.mem_coe.1 hE)
  rw [Finset.mem_biUnion] at h
  obtain ⟨j, _, hj⟩ := h
  have hj' := Finsupp.support_single_subset hj
  rw [Finset.mem_singleton] at hj'
  rw [hj']
  unfold Ogrid
  rw [Finset.coe_image]
  exact ⟨_, (gapprox_spec he d K hK _ (vec_good he d Y hY hY1 j)).1, rfl⟩

lemma output_coef (he : Orthonormal ℂ e) (d K : ℕ) (hK : 0 < K) (Y : H →L[ℂ] H)
    (ρ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) :
    (coef he d K hK Y).sum (fun E c => c * tr (E * ρ)) =
      ∑ j : Fin d, ‖CFC.sqrt ρ (gapprox he d K hK (sqX e d Y (e j)))‖ ^ 2 := by
  unfold coef
  rw [← Finsupp.sum_finsetSum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finsupp.sum_single_index (zero_mul _), one_mul, tr_rankOne_mul ρ hρ]

lemma err_bound (he : Orthonormal ℂ e) (d K : ℕ) (hK : 0 < K) (Y : H →L[ℂ] H) (hY : 0 ≤ Y)
    (hY1 : ∀ x, RCLike.re ⟪x, Y x⟫_ℂ ≤ ‖x‖ ^ 2) (ρ : H →L[ℂ] H)
    (hρ : HayashiHoeffding.IsDensityOp ρ) (hq : (d : ℝ) / (2 * (K : ℝ) ^ 2) ≤ 1) :
    |(coef he d K hK Y).sum (fun E c => c * tr (E * ρ)) - tr ((Pd e d * Y * Pd e d) * ρ)| ≤
      3 * d * Real.sqrt (d / (2 * (K : ℝ) ^ 2)) := by
  rw [output_coef he d K hK Y ρ hρ]
  conv_lhs => rw [(decomp he d Y hY hY1).1]
  rw [tr_sum_rankOne_mul ρ hρ, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j : Fin d,
      |‖CFC.sqrt ρ (gapprox he d K hK (sqX e d Y (e j)))‖ ^ 2 -
        ‖CFC.sqrt ρ (CFC.sqrt (Pd e d * Y * Pd e d) (e j))‖ ^ 2| ≤
      3 * Real.sqrt (d / (2 * (K : ℝ) ^ 2)) := by
    intro j
    have hg := gapprox_spec he d K hK _ (vec_good he d Y hY hY1 j)
    have hv := (vec_good he d Y hY hY1 j).2
    have hη : ‖sqX e d Y (e j) - gapprox he d K hK (sqX e d Y (e j))‖ ≤
        Real.sqrt (d / (2 * (K : ℝ) ^ 2)) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hg.2
    have hη1 : ‖sqX e d Y (e j) - gapprox he d K hK (sqX e d Y (e j))‖ ≤ 1 :=
      hη.trans (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hq)
    rw [abs_sub_comm]
    exact (sq_diff_le ρ hρ _ _ hv hη1).trans (by linarith)
  calc ∑ j : Fin d, |‖CFC.sqrt ρ (gapprox he d K hK (sqX e d Y (e j)))‖ ^ 2 -
        ‖CFC.sqrt ρ (CFC.sqrt (Pd e d * Y * Pd e d) (e j))‖ ^ 2|
      ≤ ∑ _j : Fin d, 3 * Real.sqrt (d / (2 * (K : ℝ) ^ 2)) :=
        Finset.sum_le_sum (fun j _ => hterm j)
    _ = 3 * d * Real.sqrt (d / (2 * (K : ℝ) ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Decode

section Final

attribute [local instance] Classical.propDecidable

variable {e : ℕ → H}

lemma isPos_rankOne_self (v : H) : (rankOne ℂ v v).IsPositive := by
  refine ⟨?_, fun x => ?_⟩
  · have : IsSelfAdjoint (rankOne ℂ v v) := by
      rw [isSelfAdjoint_iff', adjoint_rankOne]
    exact this.isSymmetric
  · rw [reApplyInnerSelf_apply, rankOne_apply, inner_smul_left]
    rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    positivity

/-- The decoding operation (constant in `k`): semi-algebra `Σ`, grid coefficients. -/
def decOp (he : Orthonormal ℂ e) (d K : ℕ) (hK : 0 < K) (N' : OpMeasure H) :
    DecodingOp (Ogrid e d K) N'.Ω where
  S := {F | MeasurableSet F}
  semiAlg := ⟨IsSetRing.isSetSemiring ⟨MeasurableSet.empty, fun _ _ hs ht => hs.union ht,
    fun _ _ hs ht => hs.diff ht⟩, MeasurableSet.univ⟩
  generates := MeasurableSpace.generateFrom_measurableSet
  disjUnion := fun _ hA _ hB _ => MeasurableSet.union hA hB
  p := fun F => if h : Good e d (N'.eff F) then coef he d K hK (Classical.choose h) else 0
  p_nonneg := fun F E => by
    split_ifs with h
    · exact coef_nonneg he d K hK _ E
    · simp
  p_support := fun F => by
    split_ifs with h
    · obtain ⟨hY, hY1, -⟩ := Classical.choose_spec h
      exact coef_support he d K hK _ hY hY1
    · simp

lemma decOp_error_le (he : Orthonormal ℂ e) (d K : ℕ) (hK : 0 < K)
    (hq : (d : ℝ) / (2 * (K : ℝ) ^ 2) ≤ 1) (N : POVM H) (ρ : DensityOp H) :
    (decOp he d K hK (N.toOpMeasure.restrict (Pd e d))).error
        (N.toOpMeasure.restrict (Pd e d)) ρ.1 ≤
      ENNReal.ofReal (3 * d * Real.sqrt (d / (2 * (K : ℝ) ^ 2))) := by
  unfold DecodingOp.error
  refine iSup₂_le (fun F _ => ENNReal.ofReal_le_ofReal ?_)
  have hgood : Good e d ((N.toOpMeasure.restrict (Pd e d)).eff F) :=
    ⟨N.eff F, N.eff_nonneg F, re_inner_eff_le N F, rfl⟩
  unfold DecodingOp.output
  simp only [decOp]
  rw [dif_pos hgood]
  obtain ⟨hY, hY1, hX⟩ := Classical.choose_spec hgood
  have htr : tr ((N.toOpMeasure.restrict (Pd e d)).eff F * ρ.1) =
      tr ((Pd e d * Classical.choose hgood * Pd e d) * ρ.1) := by rw [← hX]
  rw [htr]
  exact err_bound he d K hK _ hY hY1 ρ.1 ρ.2 hq

lemma num_q (n : ℕ) : (((2 ^ n : ℕ) : ℝ)) / (2 * (((4 ^ n : ℕ) : ℝ)) ^ 2) ≤ 1 := by
  push_cast
  have hx : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have h4 : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4, div_le_one (by positivity)]
  have h1 : (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ n) ^ 4 := le_self_pow₀ hx (by norm_num)
  have h2 : (((2 : ℝ) ^ n) ^ 2) ^ 2 = ((2 : ℝ) ^ n) ^ 4 := by ring
  rw [h2]
  have h3 : 0 ≤ ((2 : ℝ) ^ n) ^ 4 := by positivity
  linarith

lemma num_err (n : ℕ) :
    3 * ((2 ^ n : ℕ) : ℝ) * Real.sqrt (((2 ^ n : ℕ) : ℝ) / (2 * (((4 ^ n : ℕ) : ℝ)) ^ 2)) <
      4 * Real.sqrt ((1 / 2 : ℝ) ^ n) := by
  push_cast
  set x : ℝ := (2 : ℝ) ^ n with hxdef
  have hx : (1 : ℝ) ≤ x := one_le_pow₀ (by norm_num)
  have hx0 : (0 : ℝ) < x := by linarith
  have h4 : (4 : ℝ) ^ n = x ^ 2 := by
    rw [hxdef, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hh : (1 / 2 : ℝ) ^ n = 1 / x := by rw [one_div_pow]
  rw [h4, hh]
  have e1 : x * Real.sqrt (x / (2 * (x ^ 2) ^ 2)) = Real.sqrt (1 / (2 * x)) := by
    have hs : Real.sqrt (x ^ 2) = x := Real.sqrt_sq hx0.le
    calc x * Real.sqrt (x / (2 * (x ^ 2) ^ 2))
        = Real.sqrt (x ^ 2) * Real.sqrt (x / (2 * (x ^ 2) ^ 2)) := by rw [hs]
      _ = Real.sqrt (x ^ 2 * (x / (2 * (x ^ 2) ^ 2))) := (Real.sqrt_mul (sq_nonneg x) _).symm
      _ = Real.sqrt (1 / (2 * x)) := by congr 1; field_simp; try ring
  have e2 : Real.sqrt (1 / (2 * x)) ≤ Real.sqrt (1 / x) := by
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ (by positivity) hx0]
    linarith
  have e3 : 0 < Real.sqrt (1 / x) := Real.sqrt_pos.2 (by positivity)
  calc 3 * x * Real.sqrt (x / (2 * (x ^ 2) ^ 2))
      = 3 * (x * Real.sqrt (x / (2 * (x ^ 2) ^ 2))) := by ring
    _ = 3 * Real.sqrt (1 / (2 * x)) := by rw [e1]
    _ ≤ 3 * Real.sqrt (1 / x) := by linarith
    _ < 4 * Real.sqrt (1 / x) := by linarith

lemma decodable_univ (he : Orthonormal ℂ e) (n : ℕ) :
    Decodable (restrictSet (Pd e (2 ^ n)) (Set.univ : Set (POVM H))) (Ogrid e (2 ^ n) (4 ^ n))
      (4 * Real.sqrt ((1 / 2 : ℝ) ^ n)) := by
  have hK : 0 < 4 ^ n := by positivity
  refine ⟨fun N' _ => decOp he (2 ^ n) (4 ^ n) hK N', fun ρ => ?_⟩
  rw [Filter.limsup_const]
  have hpos : 0 < 4 * Real.sqrt ((1 / 2 : ℝ) ^ n) := by
    have : 0 < Real.sqrt ((1 / 2 : ℝ) ^ n) := Real.sqrt_pos.2 (by positivity)
    linarith
  calc (⨆ N' ∈ restrictSet (Pd e (2 ^ n)) (Set.univ : Set (POVM H)),
        (decOp he (2 ^ n) (4 ^ n) hK N').error N' ρ.1)
      ≤ ENNReal.ofReal (3 * ((2 ^ n : ℕ) : ℝ) *
          Real.sqrt (((2 ^ n : ℕ) : ℝ) / (2 * (((4 ^ n : ℕ) : ℝ)) ^ 2))) := by
        refine iSup₂_le (fun N' hN' => ?_)
        obtain ⟨N, -, rfl⟩ := hN'
        exact decOp_error_le he (2 ^ n) (4 ^ n) hK (num_q n) N ρ
    _ < ENNReal.ofReal (4 * Real.sqrt ((1 / 2 : ℝ) ^ n)) :=
        (ENNReal.ofReal_lt_ofReal_iff hpos).2 (num_err n)

lemma exponent_bound (n : ℕ) :
    (((2 * n + 2) * (2 * 2 ^ n) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) + Real.logb 2 n + 3) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_natCast,
      Real.rpow_logb (by norm_num) (by norm_num) hn']
    push_cast
    have h3 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
    rw [h3]
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    nlinarith

lemma encard_Ogrid_le (n : ℕ) :
    ((Ogrid e (2 ^ n) (4 ^ n)).encard : ℝ≥0∞) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) + Real.logb 2 n + 3))) := by
  unfold Ogrid
  rw [Set.encard_coe_eq_coe_finsetCard]
  have h1 : ((gridV e (2 ^ n) (4 ^ n)).image (fun g => rankOne ℂ g g)).card ≤
      2 ^ ((2 * n + 2) * (2 * 2 ^ n)) := by
    refine (Finset.card_image_le).trans ((card_gridV_le e _ _).trans ?_)
    have h4 : 2 * 4 ^ n + 1 ≤ 4 ^ (n + 1) := by
      rw [pow_succ]; have := Nat.one_le_pow n 4 (by norm_num); omega
    have h5 : 2 * 4 ^ n + 1 ≤ 2 ^ (2 * n + 2) := by
      calc 2 * 4 ^ n + 1 ≤ 4 ^ (n + 1) := h4
        _ = 2 ^ (2 * n + 2) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
    calc (2 * 4 ^ n + 1) ^ (2 * 2 ^ n) ≤ (2 ^ (2 * n + 2)) ^ (2 * 2 ^ n) :=
          Nat.pow_le_pow_left h5 _
      _ = 2 ^ ((2 * n + 2) * (2 * 2 ^ n)) := (pow_mul _ _ _).symm
  calc (((((gridV e (2 ^ n) (4 ^ n)).image (fun g => rankOne ℂ g g)).card : ℕ∞)) : ℝ≥0∞)
      ≤ ((2 ^ ((2 * n + 2) * (2 * 2 ^ n)) : ℕ) : ℝ≥0∞) := by
        simp only [ENat.toENNReal_coe]
        exact_mod_cast h1
    _ = ENNReal.ofReal (((2 ^ ((2 * n + 2) * (2 * 2 ^ n)) : ℕ) : ℝ)) :=
        (ENNReal.ofReal_natCast _).symm
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) + Real.logb 2 n + 3))) := by
        apply ENNReal.ofReal_le_ofReal
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (exponent_bound n)

lemma Ogrid_pos (e : ℕ → H) (d K : ℕ) : ∀ E ∈ Ogrid e d K, 0 ≤ E := by
  intro E hE
  unfold Ogrid at hE
  rw [Finset.coe_image] at hE
  obtain ⟨g, -, rfl⟩ := hE
  exact (nonneg_iff_isPositive _).2 (isPos_rankOne_self g)

end Final

end LemB10Aux

open AgainstProb LemB10Aux

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℂ H) :
    AsymptoticEntropyAtMost (Set.univ : Set (POVM H))
      (fun n => (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) + Real.logb 2 n + 3))) := by
  obtain ⟨e, he⟩ := exists_orthonormal_seq hinf
  refine ⟨fun n => Pd e (2 ^ n), nested_Pd he, fun n => 4 * Real.sqrt ((1 / 2 : ℝ) ^ n), ?_,
    fun n => ⟨Ogrid e (2 ^ n) (4 ^ n), ?_, encard_Ogrid_le n, decodable_univ he n⟩⟩
  · have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).sqrt).const_mul 4
    simpa using h
  · exact Ogrid_pos e (2 ^ n) (4 ^ n)

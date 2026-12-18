-- Prove2me | solution 1 for AgainstProb.lemma_B_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:57:55.524356+00:00
-- url     : https://prove2.me/submissions/2140fa22-de84-4d7c-a736-3be4d36d5931

import Mathlib
import Definitions.hex_0c.hex_98.Def_AgainstProb_Decoding

open QAlgorithms.Papers.Independent.Next46.P02 Filter Topology MeasureTheory
open scoped ENNReal InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace LemB3Aux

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

section Kit

variable {ι : Type*} (b : HilbertBasis ι ℂ H)

lemma parseval_norm (x : H) : HasSum (fun j => ‖⟪b j, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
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

lemma hs_adjoint (A : H →L[ℂ] H) (hA : Summable (fun i => ‖A (b i)‖ ^ 2)) :
    Summable (fun i => ‖adjoint A (b i)‖ ^ 2) := by
  have e1 : ∀ i, ENNReal.ofReal (‖A (b i)‖ ^ 2) =
      ∑' j, ENNReal.ofReal (‖⟪b j, A (b i)⟫_ℂ‖ ^ 2) := by
    intro i
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (parseval_norm b _).summable,
      (parseval_norm b _).tsum_eq]
  have e2 : ∀ j, ENNReal.ofReal (‖adjoint A (b j)‖ ^ 2) =
      ∑' i, ENNReal.ofReal (‖⟪b j, A (b i)⟫_ℂ‖ ^ 2) := by
    intro j
    have hh : ∀ i, ‖⟪b j, A (b i)⟫_ℂ‖ = ‖⟪b i, adjoint A (b j)⟫_ℂ‖ := fun i => by
      rw [adjoint_inner_right, norm_inner_symm]
    simp only [hh]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (parseval_norm b _).summable,
      (parseval_norm b _).tsum_eq]
  have htot : ∑' j, ENNReal.ofReal (‖adjoint A (b j)‖ ^ 2) =
      ∑' i, ENNReal.ofReal (‖A (b i)‖ ^ 2) := by
    simp only [e1, e2]
    exact ENNReal.tsum_comm
  have hfin : ∑' j, ENNReal.ofReal (‖adjoint A (b j)‖ ^ 2) ≠ ⊤ := by
    rw [htot, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hA]
    exact ENNReal.ofReal_ne_top
  have := ENNReal.summable_toReal hfin
  simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using this

lemma hasSum_swap (A B : H →L[ℂ] H) (hA : Summable (fun i => ‖A (b i)‖ ^ 2))
    (hB : Summable (fun i => ‖B (b i)‖ ^ 2)) :
    HasSum (fun i => ⟪A (b i), B (b i)⟫_ℂ) (∑' j, ⟪adjoint B (b j), adjoint A (b j)⟫_ℂ) := by
  set f : ι × ι → ℂ := fun p => ⟪A (b p.1), b p.2⟫_ℂ * ⟪b p.2, B (b p.1)⟫_ℂ with hf
  set g : ι × ι → ℝ := fun p => (‖⟪b p.2, A (b p.1)⟫_ℂ‖ ^ 2 + ‖⟪b p.2, B (b p.1)⟫_ℂ‖ ^ 2) / 2
    with hg
  have hfg : ∀ p, ‖f p‖ ≤ g p := by
    intro p
    rw [hf, hg]
    simp only
    rw [norm_mul, norm_inner_symm (A (b p.1))]
    nlinarith [sq_nonneg (‖⟪b p.2, A (b p.1)⟫_ℂ‖ - ‖⟪b p.2, B (b p.1)⟫_ℂ‖)]
  have hgs : Summable g := by
    rw [summable_prod_of_nonneg (fun p => by rw [hg]; positivity)]
    refine ⟨fun i => ?_, ?_⟩
    · exact (((parseval_norm b (A (b i))).add (parseval_norm b (B (b i)))).div_const 2).summable
    · have : (fun i => ∑' j, g (i, j)) = fun i => (‖A (b i)‖ ^ 2 + ‖B (b i)‖ ^ 2) / 2 := by
        funext i
        exact (((parseval_norm b (A (b i))).add (parseval_norm b (B (b i)))).div_const 2).tsum_eq
      rw [this]
      exact (hA.add hB).div_const 2
  have hfs : Summable f := Summable.of_norm_bounded hgs hfg
  have h1 : ∀ i, HasSum (fun j => f (i, j)) ⟪A (b i), B (b i)⟫_ℂ := by
    intro i
    exact b.hasSum_inner_mul_inner (A (b i)) (B (b i))
  have h2 : ∀ j, HasSum (fun i => f (i, j)) ⟪adjoint B (b j), adjoint A (b j)⟫_ℂ := by
    intro j
    have h := b.hasSum_inner_mul_inner (adjoint B (b j)) (adjoint A (b j))
    refine h.congr_fun (fun i => ?_)
    rw [hf]
    simp only
    rw [adjoint_inner_left, adjoint_inner_right, mul_comm]
  have hA1 := hfs.hasSum.prod_fiberwise h1
  have hA2 := hfs.prod_symm.hasSum.prod_fiberwise h2
  have heq : ∑' j, ⟪adjoint B (b j), adjoint A (b j)⟫_ℂ = ∑' p, f p := by
    rw [hA2.tsum_eq]
    exact (Equiv.prodComm ι ι).tsum_eq f
  rw [heq]
  exact hA1

end Kit

section TraceDensity

lemma sqrt_facts (ρ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) :
    (CFC.sqrt ρ).IsPositive ∧ adjoint (CFC.sqrt ρ) = CFC.sqrt ρ ∧
      CFC.sqrt ρ * CFC.sqrt ρ = ρ ∧
      HasSum (fun i => ‖CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) i)‖ ^ 2)
        1 := by
  set R := CFC.sqrt ρ with hR
  have hRR : R * R = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.1
  have hRpos : R.IsPositive := (nonneg_iff_isPositive R).1 (CFC.sqrt_nonneg ρ)
  have hRa : adjoint R = R := isSelfAdjoint_iff'.1 hRpos.isSelfAdjoint
  refine ⟨hRpos, hRa, hRR, ?_⟩
  have hdiag : ∀ i, ‖R ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) i)‖ ^ 2 =
      RCLike.re (basisDiagonal referenceBasis ρ i) := by
    intro i
    rw [basisDiagonal, ← hRR, ContinuousLinearMap.mul_apply, ← adjoint_inner_left, hRa,
      inner_self_eq_norm_sq_to_K]
    first
      | (rw [← RCLike.ofReal_pow, RCLike.ofReal_re])
      | (norm_cast)
      | simp
  simp only [hdiag]
  exact hasSum_re_diag ρ hρ

lemma hasSum_trace (X ρ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) :
    HasSum (fun i => basisDiagonal referenceBasis (X * ρ) i)
      (∑' j, ⟪CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j),
        X (CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j))⟫_ℂ) := by
  obtain ⟨hRpos, hRa, hRR, hsumR⟩ := sqrt_facts ρ hρ
  set R := CFC.sqrt ρ with hR
  set b := (referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) with hb
  have hXR : Summable (fun i => ‖(X * R) (b i)‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_)
      (hsumR.summable.mul_left (‖X‖ ^ 2))
    rw [ContinuousLinearMap.mul_apply, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (X.le_opNorm _) 2
  have hadj : adjoint (X * R) = R * adjoint X := by
    rw [mul_def, adjoint_comp, hRa, ← mul_def]
  have hA : Summable (fun i => ‖(R * adjoint X) (b i)‖ ^ 2) := by
    have := hs_adjoint b (X * R) hXR
    rwa [hadj] at this
  have h := hasSum_swap b (R * adjoint X) R hA hsumR.summable
  have hadj2 : adjoint (R * adjoint X) = X * R := by
    rw [mul_def, adjoint_comp, hRa, adjoint_adjoint, ← mul_def]
  rw [hRa, hadj2] at h
  refine h.congr_fun (fun i => ?_)
  calc basisDiagonal referenceBasis (X * ρ) i = ⟪b i, X (R (R (b i)))⟫_ℂ := by
        rw [basisDiagonal, ← hRR]; rfl
    _ = ⟪adjoint X (b i), R (R (b i))⟫_ℂ := (adjoint_inner_left X (R (R (b i))) (b i)).symm
    _ = ⟪adjoint R (adjoint X (b i)), R (b i)⟫_ℂ :=
        (adjoint_inner_left R (R (b i)) (adjoint X (b i))).symm
    _ = ⟪(R * adjoint X) (b i), R (b i)⟫_ℂ := by rw [hRa]; rfl

lemma summable_inner_trace (X ρ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) :
    Summable (fun j => ⟪CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j),
        X (CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j))⟫_ℂ) := by
  obtain ⟨-, -, -, hsumR⟩ := sqrt_facts ρ hρ
  refine Summable.of_norm_bounded (hsumR.summable.mul_left ‖X‖) (fun j => ?_)
  refine (norm_inner_le_norm _ _).trans ?_
  have := X.le_opNorm (CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j))
  nlinarith [norm_nonneg (CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j))]

lemma tr_bounds (X ρ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) (hX : 0 ≤ X)
    (hX1 : ∀ x, RCLike.re ⟪x, X x⟫_ℂ ≤ ‖x‖ ^ 2) : 0 ≤ tr (X * ρ) ∧ tr (X * ρ) ≤ 1 := by
  obtain ⟨-, -, -, hsumR⟩ := sqrt_facts ρ hρ
  have h := hasSum_trace X ρ hρ
  have hs := (summable_inner_trace X ρ hρ).hasSum
  have hre := hs.mapL Complex.reCLM
  have htr : tr (X * ρ) = ∑' j, Complex.reCLM
      ⟪CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j),
        X (CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j))⟫_ℂ := by
    unfold tr basisOperatorTrace
    rw [h.tsum_eq, hre.tsum_eq]
    rfl
  have hpos : ∀ j, 0 ≤ Complex.reCLM
      ⟪CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j),
        X (CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j))⟫_ℂ :=
    fun j => ((nonneg_iff_isPositive X).1 hX).re_inner_nonneg_right _
  refine ⟨?_, ?_⟩
  · rw [htr]; exact tsum_nonneg hpos
  · rw [htr, ← hsumR.tsum_eq]
    exact hre.summable.tsum_le_tsum (fun j => hX1 _) hsumR.summable

lemma tr_sub (X ρ σ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ)
    (hσ : HayashiHoeffding.IsDensityOp σ) :
    tr (X * (ρ - σ)) = tr (X * ρ) - tr (X * σ) := by
  have h := (hasSum_trace X ρ hρ).sub (hasSum_trace X σ hσ)
  have h' : HasSum (fun i => basisDiagonal referenceBasis (X * (ρ - σ)) i)
      ((∑' j, ⟪CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j),
        X (CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j))⟫_ℂ) -
       (∑' j, ⟪CFC.sqrt σ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j),
        X (CFC.sqrt σ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j))⟫_ℂ)) := by
    refine h.congr_fun (fun i => ?_)
    simp only [basisDiagonal, mul_sub, ContinuousLinearMap.sub_apply, inner_sub_right]
  unfold tr basisOperatorTrace
  rw [h'.tsum_eq, (hasSum_trace X ρ hρ).tsum_eq, (hasSum_trace X σ hσ).tsum_eq, Complex.sub_re]

lemma tr_finsupp (c : (H →L[ℂ] H) →₀ ℝ) (ρ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) :
    tr ((c.sum fun E a => a • E) * ρ) = c.sum (fun E a => a * tr (E * ρ)) := by
  unfold Finsupp.sum
  have h := hasSum_sum (s := c.support) (fun E _ => (hasSum_trace E ρ hρ).mul_left ((c E : ℝ) : ℂ))
  have h' : HasSum (fun i => basisDiagonal referenceBasis ((∑ E ∈ c.support, c E • E) * ρ) i)
      (∑ E ∈ c.support, ((c E : ℝ) : ℂ) *
        ∑' j, ⟪CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j),
          E (CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j))⟫_ℂ) := by
    refine h.congr_fun (fun i => ?_)
    simp only [basisDiagonal, ContinuousLinearMap.mul_apply, ContinuousLinearMap.coe_sum',
      Finset.sum_apply, ContinuousLinearMap.smul_apply, inner_sum]
    apply Finset.sum_congr rfl
    intro E _
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
    first | rfl | norm_cast | simp
  unfold tr basisOperatorTrace
  rw [h'.tsum_eq, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro E _
  dsimp only
  rw [Complex.re_ofReal_mul, (hasSum_trace E ρ hρ).tsum_eq]

end TraceDensity

end LemB3Aux

open AgainstProb LemB3Aux

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (M : Set (POVM H)) (O : Set (H →L[ℂ] H)) (hO : ∀ E ∈ O, 0 ≤ E) (ε : ℝ)
    (hdec : Decodable (toOpSet M) O ε) (ρ σ : DensityOp H) :
    ∀ N ∈ M, ∃ S : Set (Set N.Ω), IsSemiAlgebra S ∧
      MeasurableSpace.generateFrom S = N.toOpMeasure.ms ∧
      ∀ F ∈ S, ∃ (c : (H →L[ℂ] H) →₀ ℝ) (NF : H →L[ℂ] H),
        (∀ E, 0 ≤ c E) ∧ ((c.support : Set (H →L[ℂ] H)) ⊆ O) ∧
        NF = c.sum (fun E a => a • E) ∧
        tr (NF * ρ.1) ≤ 1 + ε ∧ tr (NF * σ.1) ≤ 1 + ε ∧
        |(|tr (N.eff F * (ρ.1 - σ.1))| - |tr (NF * (ρ.1 - σ.1))|)| ≤ 2 * ε := by
  obtain ⟨D, hD⟩ := hdec
  have h1 := Filter.eventually_lt_of_limsup_lt (hD ρ)
  have h2 := Filter.eventually_lt_of_limsup_lt (hD σ)
  obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
  intro N hN
  have hNmem : N.toOpMeasure ∈ toOpSet M := ⟨N, hN, rfl⟩
  have herr : ∀ τ : DensityOp H,
      (⨆ N' ∈ toOpSet M, (D N' k).error N' τ.1) < ENNReal.ofReal ε →
      ∀ F ∈ (D N.toOpMeasure k).S,
        |(D N.toOpMeasure k).output τ.1 F - tr (N.eff F * τ.1)| < ε := by
    intro τ hτ F hF
    have hle1 : ENNReal.ofReal |(D N.toOpMeasure k).output τ.1 F - tr (N.eff F * τ.1)| ≤
        (D N.toOpMeasure k).error N.toOpMeasure τ.1 := by
      unfold DecodingOp.error
      exact le_iSup₂ (f := fun F (_ : F ∈ (D N.toOpMeasure k).S) =>
        ENNReal.ofReal |(D N.toOpMeasure k).output τ.1 F - tr (N.toOpMeasure.eff F * τ.1)|) F hF
    have hle2 : (D N.toOpMeasure k).error N.toOpMeasure τ.1 ≤
        ⨆ N' ∈ toOpSet M, (D N' k).error N' τ.1 :=
      le_iSup₂ (f := fun N' (_ : N' ∈ toOpSet M) => (D N' k).error N' τ.1) N.toOpMeasure hNmem
    exact ((ENNReal.ofReal_lt_ofReal_iff').1 (lt_of_le_of_lt (hle1.trans hle2) hτ)).1
  refine ⟨(D N.toOpMeasure k).S, (D N.toOpMeasure k).semiAlg, (D N.toOpMeasure k).generates,
    fun F hF => ?_⟩
  refine ⟨(D N.toOpMeasure k).p F, ((D N.toOpMeasure k).p F).sum (fun E a => a • E),
    (D N.toOpMeasure k).p_nonneg F, (D N.toOpMeasure k).p_support F, rfl, ?_⟩
  have hoρ : tr (((D N.toOpMeasure k).p F).sum (fun E a => a • E) * ρ.1) =
      (D N.toOpMeasure k).output ρ.1 F := tr_finsupp _ _ ρ.2
  have hoσ : tr (((D N.toOpMeasure k).p F).sum (fun E a => a • E) * σ.1) =
      (D N.toOpMeasure k).output σ.1 F := tr_finsupp _ _ σ.2
  have eρ := abs_lt.1 (herr ρ hk1 F hF)
  have eσ := abs_lt.1 (herr σ hk2 F hF)
  have bρ := tr_bounds (N.eff F) ρ.1 ρ.2 (N.eff_nonneg F) (re_inner_eff_le N F)
  have bσ := tr_bounds (N.eff F) σ.1 σ.2 (N.eff_nonneg F) (re_inner_eff_le N F)
  refine ⟨by rw [hoρ]; linarith, by rw [hoσ]; linarith, ?_⟩
  rw [tr_sub _ _ _ ρ.2 σ.2, tr_sub _ _ _ ρ.2 σ.2, hoρ, hoσ]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [abs_le]
  constructor <;> linarith

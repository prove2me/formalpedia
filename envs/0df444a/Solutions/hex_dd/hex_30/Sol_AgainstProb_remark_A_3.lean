-- Prove2me | solution 1 for AgainstProb.remark_A_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:16:44.466058+00:00
-- url     : https://prove2.me/submissions/ea98e5dc-814b-46ae-b1f3-06fdb2d9ec15

import Mathlib
import Definitions.hex_9c.hex_eb.Def_AgainstProb_Quantum

open QAlgorithms.Papers.Independent.Next46.P02 Filter Topology MeasureTheory
open scoped ENNReal InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace RemA3Aux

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

end TraceDensity

section C7

lemma isPos_rankOne_self (v : H) : (rankOne ℂ v v).IsPositive := by
  refine ⟨?_, fun x => ?_⟩
  · have : IsSelfAdjoint (rankOne ℂ v v) := by
      rw [isSelfAdjoint_iff', adjoint_rankOne]
    exact this.isSymmetric
  · rw [reApplyInnerSelf_apply, rankOne_apply, inner_smul_left]
    rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    positivity

lemma hasSum_mul_rankOne (X : H →L[ℂ] H) (u w : H) :
    HasSum (fun i => basisDiagonal referenceBasis (X * rankOne ℂ u w) i) ⟪w, X u⟫_ℂ := by
  have h := (referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H).hasSum_inner_mul_inner w (X u)
  refine h.congr_fun ?_
  intro i
  simp only [basisDiagonal, ContinuousLinearMap.mul_apply, rankOne_apply, map_smul, inner_smul_right]

lemma hasSum_mul_finrank {ι : Type*} (X : H →L[ℂ] H) (s : Finset ι) (c : ι → ℂ)
    (u w : ι → H) :
    HasSum (fun i => basisDiagonal referenceBasis
        (X * ∑ p ∈ s, c p • rankOne ℂ (u p) (w p)) i)
      (∑ p ∈ s, c p * ⟪w p, X (u p)⟫_ℂ) := by
  have h := hasSum_sum (s := s) (fun p _ => (hasSum_mul_rankOne X (u p) (w p)).mul_left (c p))
  refine h.congr_fun ?_
  intro i
  simp only [basisDiagonal, ContinuousLinearMap.mul_apply, ContinuousLinearMap.coe_sum',
    Finset.sum_apply, ContinuousLinearMap.smul_apply, map_sum, map_smul, inner_sum,
    inner_smul_right]

lemma isDensityOp_of_hasSum (ρ : H →L[ℂ] H) (hpos : ρ.IsPositive)
    (h : HasSum (fun i => basisDiagonal referenceBasis ρ i) 1) :
    HayashiHoeffding.IsDensityOp ρ := by
  have hmod : hilbertOperatorModulus ρ = ρ := by
    unfold hilbertOperatorModulus
    apply hilbertPositiveSqrt_eq' _ ρ hpos
    have : adjoint ρ = ρ := (isSelfAdjoint_iff'.1 hpos.isSelfAdjoint)
    rw [this]
  refine ⟨(nonneg_iff_isPositive ρ).2 hpos, ?_, ?_⟩
  · unfold IsModulusTraceClass
    rw [hmod]
    exact (h.mapL Complex.reCLM).summable
  · exact h.tsum_eq

lemma modulus_sub_of_orth (A B : H →L[ℂ] H) (hA : A.IsPositive) (hB : B.IsPositive)
    (hAB : A * B = 0) (hBA : B * A = 0) :
    hilbertOperatorModulus (A - B) = A + B := by
  unfold hilbertOperatorModulus
  apply hilbertPositiveSqrt_eq' _ (A + B) (hA.add hB)
  have hAa : adjoint A = A := isSelfAdjoint_iff'.1 hA.isSelfAdjoint
  have hBa : adjoint B = B := isSelfAdjoint_iff'.1 hB.isSelfAdjoint
  rw [map_sub, hAa, hBa]
  have e1 : (A + B).comp (A + B) = A * A + A * B + (B * A + B * B) := by
    simp only [← mul_def, mul_add, add_mul]; abel
  have e2 : (A - B).comp (A - B) = A * A - A * B - (B * A - B * B) := by
    simp only [← mul_def, mul_sub, sub_mul]; abel
  rw [e1, e2, hAB, hBA]
  abel

lemma traceNorm_sub_of_orth (A B : H →L[ℂ] H) (hA : A.IsPositive) (hB : B.IsPositive)
    (hAB : A * B = 0) (hBA : B * A = 0)
    (hsA : HasSum (fun i => basisDiagonal referenceBasis A i) 1)
    (hsB : HasSum (fun i => basisDiagonal referenceBasis B i) 1) :
    modulusTraceNorm (A - B) = 2 := by
  unfold modulusTraceNorm
  rw [modulus_sub_of_orth A B hA hB hAB hBA]
  have h := (hsA.add hsB).mapL Complex.reCLM
  have e : (fun i => RCLike.re (basisDiagonal referenceBasis (A + B) i)) =
      (fun i => Complex.reCLM (basisDiagonal referenceBasis A i + basisDiagonal referenceBasis B i)) := by
    funext i
    simp [basisDiagonal, inner_add_right]
  rw [e, h.tsum_eq]
  simp; norm_num

lemma hasSum_rankOne_mul (ρ : H →L[ℂ] H) (u w : H) :
    HasSum (fun i => basisDiagonal referenceBasis (rankOne ℂ u w * ρ) i)
      ⟪adjoint ρ w, u⟫_ℂ := by
  have h := (referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H).hasSum_inner_mul_inner
    (adjoint ρ w) u
  refine h.congr_fun (fun i => ?_)
  simp only [basisDiagonal, ContinuousLinearMap.mul_apply, rankOne_apply, inner_smul_right,
    adjoint_inner_left]

end C7

section Topo

lemma probRep_split (N : POVM H) (x y z : DensityOp H) (F : Set N.Ω) :
    probRep N.toOpMeasure (z.1 - y.1) F =
      probRep N.toOpMeasure (z.1 - x.1) F + probRep N.toOpMeasure (x.1 - y.1) F := by
  unfold probRep
  rw [tr_sub _ _ _ z.2 y.2, tr_sub _ _ _ z.2 x.2, tr_sub _ _ _ x.2 y.2]
  ring

lemma sum_le_tvNorm {Ω : Type*} [MeasurableSpace Ω] (μ : Set Ω → ℝ) (n : ℕ) (F : Fin n → Set Ω)
    (hF : (∀ i, MeasurableSet (F i)) ∧ Pairwise (Function.onFun Disjoint F)) :
    ∑ i, ENNReal.ofReal |μ (F i)| ≤ tvNorm μ := by
  unfold tvNorm
  exact le_iSup_of_le n (le_iSup_of_le F (le_iSup_of_le hF le_rfl))

lemma tvNorm_add_le {Ω : Type*} [MeasurableSpace Ω] (μ ν : Set Ω → ℝ) :
    tvNorm (fun F => μ F + ν F) ≤ tvNorm μ + tvNorm ν := by
  conv_lhs => unfold tvNorm
  refine iSup_le (fun n => iSup_le (fun F => iSup_le (fun hF => ?_)))
  calc ∑ i, ENNReal.ofReal |μ (F i) + ν (F i)|
      ≤ ∑ i, (ENNReal.ofReal |μ (F i)| + ENNReal.ofReal |ν (F i)|) :=
        Finset.sum_le_sum (fun i _ =>
          (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ENNReal.ofReal_add_le)
    _ = ∑ i, ENNReal.ofReal |μ (F i)| + ∑ i, ENNReal.ofReal |ν (F i)| := Finset.sum_add_distrib
    _ ≤ tvNorm μ + tvNorm ν := add_le_add (sum_le_tvNorm μ n F hF) (sum_le_tvNorm ν n F hF)

lemma dM_triangle (M : Set (POVM H)) (x y z : DensityOp H) :
    dM M z y ≤ dM M z x + dM M x y := by
  unfold dM
  rw [← mul_add]
  gcongr
  unfold normM
  refine iSup₂_le (fun N hN => ?_)
  have e : probRep N.toOpMeasure (z.1 - y.1) =
      fun F => probRep N.toOpMeasure (z.1 - x.1) F + probRep N.toOpMeasure (x.1 - y.1) F := by
    funext F; exact probRep_split N x y z F
  rw [e]
  refine (tvNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact le_iSup₂ (f := fun N (_ : N ∈ M) => tvNorm (probRep N.toOpMeasure (z.1 - x.1))) N hN
  · exact le_iSup₂ (f := fun N (_ : N ∈ M) => tvNorm (probRep N.toOpMeasure (x.1 - y.1))) N hN

lemma nhds_topOf {X : Type*} (d : X → X → ℝ≥0∞) (htri : ∀ x y z, d z y ≤ d z x + d x y)
    {U : Set X} (hU : IsOpen[topOf d] U) {x : X} (hx : x ∈ U) :
    ∃ r : ℝ≥0∞, 0 < r ∧ ∀ y, d x y < r → y ∈ U := by
  induction hU generalizing x with
  | basic s hs =>
    obtain ⟨z, r', hr', rfl⟩ := hs
    have hzx : d z x < r' := hx
    refine ⟨r' - d z x, tsub_pos_of_lt hzx, fun y hy => ?_⟩
    show d z y < r'
    have hne : d z x ≠ ⊤ := ne_top_of_lt hzx
    calc d z y ≤ d z x + d x y := htri x y z
      _ < d z x + (r' - d z x) := ENNReal.add_lt_add_left hne hy
      _ = r' := add_tsub_cancel_of_le hzx.le
  | univ => exact ⟨1, one_pos, fun y _ => Set.mem_univ y⟩
  | inter s t _ _ ihs iht =>
    obtain ⟨r1, hr1, h1⟩ := ihs hx.1
    obtain ⟨r2, hr2, h2⟩ := iht hx.2
    exact ⟨min r1 r2, lt_min hr1 hr2, fun y hy =>
      ⟨h1 y (lt_of_lt_of_le hy (min_le_left _ _)), h2 y (lt_of_lt_of_le hy (min_le_right _ _))⟩⟩
  | sUnion S _ ih =>
    obtain ⟨s, hsS, hxs⟩ := hx
    obtain ⟨r, hr, h⟩ := ih s hsS hxs
    exact ⟨r, hr, fun y hy => ⟨s, hsS, h y hy⟩⟩

end Topo

section Ops

/-- `α 1 + β |u⟩⟨w| + γ |u'⟩⟨w'|`. -/
def Op3 (α β γ : ℂ) (u w u' w' : H) : H →L[ℂ] H :=
  α • (1 : H →L[ℂ] H) + β • rankOne ℂ u w + γ • rankOne ℂ u' w'

lemma Op3_apply (α β γ : ℂ) (u w u' w' x : H) :
    Op3 α β γ u w u' w' x = α • x + (β * ⟪w, x⟫_ℂ) • u + (γ * ⟪w', x⟫_ℂ) • u' := by
  simp [Op3, rankOne_apply, smul_smul]

lemma inner_Op3 (α β γ : ℂ) (u w u' w' v : H) :
    ⟪v, Op3 α β γ u w u' w' v⟫_ℂ =
      α * ⟪v, v⟫_ℂ + β * ⟪w, v⟫_ℂ * ⟪v, u⟫_ℂ + γ * ⟪w', v⟫_ℂ * ⟪v, u'⟫_ℂ := by
  rw [Op3_apply, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right]

/-- An operator that is self-adjoint with quadratic form between `0` and `‖x‖²` is an effect. -/
lemma effect_of_form (X : H →L[ℂ] H) (hsa : IsSelfAdjoint X)
    (h0 : ∀ x, 0 ≤ RCLike.re ⟪X x, x⟫_ℂ) (h1 : ∀ x, RCLike.re ⟪X x, x⟫_ℂ ≤ ‖x‖ ^ 2) :
    0 ≤ X ∧ X ≤ 1 := by
  refine ⟨(nonneg_iff_isPositive X).2 ⟨hsa.isSymmetric, fun x => ?_⟩, ?_⟩
  · rw [reApplyInnerSelf_apply]; exact h0 x
  · rw [ContinuousLinearMap.le_def]
    have h1sa : IsSelfAdjoint (1 : H →L[ℂ] H) := star_one _
    refine ⟨(h1sa.sub hsa).isSymmetric, fun x => ?_⟩
    rw [reApplyInnerSelf_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      inner_sub_left, map_sub, inner_self_eq_norm_sq]
    have := h1 x
    linarith

end Ops

section Effects

/-- The reference Hilbert basis. -/
abbrev rb : HilbertBasis (basisIndex ℂ H) ℂ H := referenceBasis

lemma adjoint_Op3 (α β γ : ℂ) (u w u' w' : H) :
    adjoint (Op3 α β γ u w u' w') =
      Op3 ((starRingEnd ℂ) α) ((starRingEnd ℂ) β) ((starRingEnd ℂ) γ) w u w' u' := by
  have h1 : adjoint (1 : H →L[ℂ] H) = 1 := star_one _
  simp only [Op3, map_add, LinearIsometryEquiv.map_smulₛₗ, adjoint_rankOne, h1]

lemma inner_self_ofReal (x : H) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) :=
  Complex.ext (by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) x)
    (by simpa using inner_self_im (𝕜 := ℂ) x)

lemma re_form_comm (X : H →L[ℂ] H) (x : H) :
    RCLike.re ⟪X x, x⟫_ℂ = RCLike.re ⟪x, X x⟫_ℂ := inner_re_symm _ _

lemma G_effect (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (k : basisIndex ℂ H) :
    0 ≤ Op3 (1 / 2 : ℂ) ((c / 2 : ℝ) : ℂ) 0 (rb k) (rb k) (rb k) (rb k) ∧
      Op3 (1 / 2 : ℂ) ((c / 2 : ℝ) : ℂ) 0 (rb k) (rb k) (rb k) (rb k) ≤ 1 := by
  apply effect_of_form
  · rw [isSelfAdjoint_iff', adjoint_Op3]
    have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := Complex.conj_ofNat 2
    simp [Complex.conj_ofReal]
    rw [h2]
  · intro x
    rw [re_form_comm, inner_Op3]
    have e1 : ⟪rb k, x⟫_ℂ * ⟪x, rb k⟫_ℂ = ((‖⟪rb k, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm x (rb k), mul_comm, Complex.conj_mul']; push_cast; ring
    rw [mul_assoc, e1, inner_self_ofReal]
    simp only [zero_mul, add_zero, map_add, RCLike.re_to_complex, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]
    norm_num
    positivity
  · intro x
    rw [re_form_comm, inner_Op3]
    have e1 : ⟪rb k, x⟫_ℂ * ⟪x, rb k⟫_ℂ = ((‖⟪rb k, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm x (rb k), mul_comm, Complex.conj_mul']; push_cast; ring
    rw [mul_assoc, e1, inner_self_ofReal]
    have hb : ‖⟪rb k, x⟫_ℂ‖ ≤ ‖x‖ := by
      have := norm_inner_le_norm (𝕜 := ℂ) (rb k) x
      rwa [(rb).orthonormal.1 k, one_mul] at this
    simp only [zero_mul, add_zero, map_add, RCLike.re_to_complex, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]
    norm_num
    have h2 : ‖⟪rb k, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    nlinarith

lemma F_effect (z : ℂ) (hz : ‖z‖ = 1) (i j : basisIndex ℂ H) (hij : i ≠ j) :
    0 ≤ Op3 (1 / 2 : ℂ) (z / 4) ((starRingEnd ℂ) z / 4) (rb i) (rb j) (rb j) (rb i) ∧
      Op3 (1 / 2 : ℂ) (z / 4) ((starRingEnd ℂ) z / 4) (rb i) (rb j) (rb j) (rb i) ≤ 1 := by
  classical
  have hform : ∀ x : H, RCLike.re ⟪x, Op3 (1 / 2 : ℂ) (z / 4) ((starRingEnd ℂ) z / 4)
      (rb i) (rb j) (rb j) (rb i) x⟫_ℂ =
      ‖x‖ ^ 2 / 2 + (z * (⟪rb j, x⟫_ℂ * ⟪x, rb i⟫_ℂ)).re / 2 := by
    intro x
    rw [inner_Op3, inner_self_ofReal]
    have e : ⟪rb i, x⟫_ℂ * ⟪x, rb j⟫_ℂ = (starRingEnd ℂ) (⟪rb j, x⟫_ℂ * ⟪x, rb i⟫_ℂ) := by
      rw [map_mul, inner_conj_symm, inner_conj_symm, mul_comm]
    rw [mul_assoc ((starRingEnd ℂ) z / 4), e]
    simp only [map_add, RCLike.re_to_complex, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num
    ring
  have hbound : ∀ x : H, |(z * (⟪rb j, x⟫_ℂ * ⟪x, rb i⟫_ℂ)).re| ≤ ‖x‖ ^ 2 / 2 := by
    intro x
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, hz, one_mul, norm_mul, norm_inner_symm x (rb i)]
    have hbes := (rb).orthonormal.sum_inner_products_le (s := {i, j}) (x := x)
    rw [Finset.sum_pair hij] at hbes
    nlinarith [sq_nonneg (‖⟪rb j, x⟫_ℂ‖ - ‖⟪rb i, x⟫_ℂ‖)]
  apply effect_of_form
  · rw [isSelfAdjoint_iff', adjoint_Op3]
    simp only [Op3]
    have h12 : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by simp [Complex.conj_ofNat]
    have hz4 : (starRingEnd ℂ) (z / 4) = (starRingEnd ℂ) z / 4 := by simp [Complex.conj_ofNat]
    have hz4' : (starRingEnd ℂ) ((starRingEnd ℂ) z / 4) = z / 4 := by
      simp [Complex.conj_ofNat]
    rw [h12, hz4, hz4']
    abel
  · intro x
    rw [re_form_comm, hform]
    have := abs_le.1 (hbound x)
    nlinarith [sq_nonneg ‖x‖]
  · intro x
    rw [re_form_comm, hform]
    have := abs_le.1 (hbound x)
    nlinarith [sq_nonneg ‖x‖]

end Effects

section Construction

attribute [local instance] Classical.propDecidable

variable (s : ℕ ↪ basisIndex ℂ H)

/-- Weights: `0` at `s 0`, `1/(n+2)` at `s (n+1)`, `1` elsewhere. -/
def wt (k : basisIndex ℂ H) : ℝ :=
  if k = s 0 then 0 else
    if h : ∃ n, s (n + 1) = k then 1 / (((Classical.choose h : ℕ) : ℝ) + 2) else 1

lemma wt_nonneg (k : basisIndex ℂ H) : 0 ≤ wt s k := by
  unfold wt; split_ifs <;> positivity

lemma wt_le_one (k : basisIndex ℂ H) : wt s k ≤ 1 := by
  unfold wt
  split_ifs with h1 h2
  · norm_num
  · rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ ((Classical.choose h2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · exact le_rfl

lemma wt_pos (k : basisIndex ℂ H) (hk : k ≠ s 0) : 0 < wt s k := by
  unfold wt; rw [if_neg hk]; split_ifs <;> positivity

lemma wt_s0 : wt s (s 0) = 0 := by unfold wt; rw [if_pos rfl]

lemma wt_succ (n : ℕ) : wt s (s (n + 1)) = 1 / ((n : ℝ) + 2) := by
  unfold wt
  have hne : s (n + 1) ≠ s 0 := fun h => by
    have := s.injective h; omega
  rw [if_neg hne]
  have h : ∃ m, s (m + 1) = s (n + 1) := ⟨n, rfl⟩
  rw [dif_pos h]
  have hc : Classical.choose h = n := by
    have := Classical.choose_spec h
    have := s.injective this; omega
  rw [hc]

/-- `z_t ∈ {1, i}`. -/
def zt (t : Bool) : ℂ := if t then 1 else Complex.I

lemma norm_zt (t : Bool) : ‖zt t‖ = 1 := by
  unfold zt; split_ifs <;> simp

/-- The effects of the measurement set. -/
def effOp : basisIndex ℂ H ⊕ (basisIndex ℂ H × basisIndex ℂ H × Bool) → H →L[ℂ] H
  | Sum.inl k => Op3 (1 / 2 : ℂ) ((wt s k / 2 : ℝ) : ℂ) 0 (rb k) (rb k) (rb k) (rb k)
  | Sum.inr (i, j, t) =>
      if i = j then Op3 (1 / 2 : ℂ) (((0 : ℝ) / 2 : ℝ) : ℂ) 0 (rb i) (rb i) (rb i) (rb i)
      else Op3 (1 / 2 : ℂ) (zt t / 4) ((starRingEnd ℂ) (zt t) / 4) (rb i) (rb j) (rb j) (rb i)

lemma effOp_effect (x : basisIndex ℂ H ⊕ (basisIndex ℂ H × basisIndex ℂ H × Bool)) :
    0 ≤ effOp s x ∧ effOp s x ≤ 1 := by
  rcases x with k | ⟨i, j, t⟩
  · exact G_effect _ (wt_nonneg s k) (wt_le_one s k) k
  · simp only [effOp]
    split_ifs with hij
    · exact G_effect 0 le_rfl zero_le_one i
    · exact F_effect (zt t) (norm_zt t) i j hij

/-- The measurement set: the two-outcome measurements `{E, 1 - E}` of these effects. -/
def Mset : Set (POVM H) :=
  Set.range (fun x => twoOutcome (effOp s x) (effOp_effect s x).1 (effOp_effect s x).2)

end Construction

section Dist

attribute [local instance] Classical.propDecidable

lemma ib (a c : basisIndex ℂ H) : ⟪rb a, rb c⟫_ℂ = if a = c then 1 else 0 :=
  orthonormal_iff_ite.1 (rb).orthonormal a c

lemma hasSum_pure (k : basisIndex ℂ H) :
    HasSum (fun i => basisDiagonal referenceBasis (rankOne ℂ (rb k) (rb k)) i) 1 := by
  have h := hasSum_mul_rankOne (1 : H →L[ℂ] H) (rb k) (rb k)
  rw [one_mul] at h
  convert h using 1
  rw [ContinuousLinearMap.one_apply, ib, if_pos rfl]

/-- The pure basis state `|b_k⟩⟨b_k|`. -/
def pureSt (k : basisIndex ℂ H) : DensityOp H :=
  ⟨rankOne ℂ (rb k) (rb k), isDensityOp_of_hasSum _ (isPos_rankOne_self _) (hasSum_pure k)⟩

lemma tr_mul_diff (X : H →L[ℂ] H) (u v : H) :
    tr (X * (rankOne ℂ u u - rankOne ℂ v v)) = RCLike.re (⟪u, X u⟫_ℂ - ⟪v, X v⟫_ℂ) := by
  have h := (hasSum_mul_rankOne X u u).sub (hasSum_mul_rankOne X v v)
  have h' : HasSum (fun i => basisDiagonal referenceBasis (X * (rankOne ℂ u u - rankOne ℂ v v)) i)
      (⟪u, X u⟫_ℂ - ⟪v, X v⟫_ℂ) := by
    refine h.congr_fun (fun i => ?_)
    simp only [basisDiagonal, mul_sub, ContinuousLinearMap.sub_apply, inner_sub_right]
  unfold tr basisOperatorTrace
  rw [h'.tsum_eq]
  rfl

lemma tv_two (F : H →L[ℂ] H) (h0 : 0 ≤ F) (h1 : F ≤ 1) (u v : H) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    tvNorm (probRep (twoOutcome F h0 h1).toOpMeasure (rankOne ℂ u u - rankOne ℂ v v)) ≤
      ENNReal.ofReal (2 * |RCLike.re (⟪u, F u⟫_ℂ - ⟪v, F v⟫_ℂ)|) := by
  set q := RCLike.re (⟪u, F u⟫_ℂ - ⟪v, F v⟫_ℂ) with hq
  have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; simp
  have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
  have hterm : ∀ G : Set Bool,
      |probRep (twoOutcome F h0 h1).toOpMeasure (rankOne ℂ u u - rankOne ℂ v v) G| ≤
        ((if true ∈ G then 1 else 0) + (if false ∈ G then 1 else 0)) * |q| := by
    intro G
    unfold probRep
    rw [tr_mul_diff]
    show |RCLike.re (⟪u, ((if true ∈ G then F else 0) + (if false ∈ G then 1 - F else 0)) u⟫_ℂ -
      ⟪v, ((if true ∈ G then F else 0) + (if false ∈ G then 1 - F else 0)) v⟫_ℂ)| ≤ _
    by_cases ht : true ∈ G
    · by_cases hf : false ∈ G
      · simp only [ht, hf, if_true, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.one_apply, inner_add_right, inner_sub_right, huu, hvv]
        have e : ⟪u, F u⟫_ℂ + (1 - ⟪u, F u⟫_ℂ) - (⟪v, F v⟫_ℂ + (1 - ⟪v, F v⟫_ℂ)) = 0 := by ring
        rw [e, map_zero, abs_zero]; positivity
      · simp only [ht, hf, if_true, if_false, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.zero_apply, inner_add_right, inner_zero_right]
        have e : ⟪u, F u⟫_ℂ + 0 - (⟪v, F v⟫_ℂ + 0) = ⟪u, F u⟫_ℂ - ⟪v, F v⟫_ℂ := by ring
        rw [e, ← hq]; linarith [abs_nonneg q]
    · by_cases hf : false ∈ G
      · simp only [ht, hf, if_true, if_false, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply,
          ContinuousLinearMap.one_apply, inner_add_right, inner_sub_right, inner_zero_right, huu,
          hvv]
        have e : 0 + (1 - ⟪u, F u⟫_ℂ) - (0 + (1 - ⟪v, F v⟫_ℂ)) =
            -(⟪u, F u⟫_ℂ - ⟪v, F v⟫_ℂ) := by ring
        rw [e, map_neg, ← hq, abs_neg]; linarith [abs_nonneg q]
      · simp [ht, hf]
  unfold tvNorm
  refine iSup_le (fun m => iSup_le (fun G => iSup_le (fun hG => ?_)))
  obtain ⟨-, hGd⟩ := hG
  have hcard : ∀ b : Bool, ∑ i : Fin m, (if b ∈ G i then (1 : ℝ) else 0) ≤ 1 := by
    intro b
    rw [Finset.sum_boole]
    have : (Finset.univ.filter (fun i : Fin m => b ∈ G i)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha c hc
      by_contra hac
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hc
      exact Set.disjoint_left.1 (hGd hac) ha hc
    exact_mod_cast this
  calc ∑ i, ENNReal.ofReal |probRep (twoOutcome F h0 h1).toOpMeasure
        (rankOne ℂ u u - rankOne ℂ v v) (G i)|
      ≤ ∑ i, ENNReal.ofReal (((if true ∈ G i then 1 else 0) +
          (if false ∈ G i then 1 else 0)) * |q|) :=
        Finset.sum_le_sum (fun i _ => ENNReal.ofReal_le_ofReal (hterm (G i)))
    _ = ENNReal.ofReal (∑ i, ((if true ∈ G i then 1 else 0) +
          (if false ∈ G i then 1 else 0)) * |q|) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro i _
        apply mul_nonneg _ (abs_nonneg q)
        split_ifs <;> norm_num
    _ ≤ ENNReal.ofReal (2 * |q|) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← Finset.sum_mul, Finset.sum_add_distrib]
        have := hcard true
        have := hcard false
        nlinarith [abs_nonneg q]

end Dist

section Bounds

attribute [local instance] Classical.propDecidable

variable (s : ℕ ↪ basisIndex ℂ H)

lemma diag_inl (k m : basisIndex ℂ H) :
    ⟪rb m, effOp s (Sum.inl k) (rb m)⟫_ℂ = 1 / 2 + (if k = m then ((wt s k / 2 : ℝ) : ℂ) else 0) := by
  simp only [effOp, inner_Op3, ib, if_pos rfl, mul_one, zero_mul, add_zero]
  by_cases h : k = m
  · subst h; simp
  · simp [h, Ne.symm h]

lemma diag_inr (i j : basisIndex ℂ H) (t : Bool) (m : basisIndex ℂ H) :
    ⟪rb m, effOp s (Sum.inr (i, j, t)) (rb m)⟫_ℂ = 1 / 2 := by
  simp only [effOp]
  split_ifs with hij
  · simp only [inner_Op3, ib, if_pos rfl, mul_one]
    push_cast
    ring
  · simp only [inner_Op3, ib, if_pos rfl, mul_one]
    have h1 : (if j = m then (1 : ℂ) else 0) * (if m = i then 1 else 0) = 0 := by
      split_ifs with ha hb <;> simp_all
    have h2 : (if i = m then (1 : ℂ) else 0) * (if m = j then 1 else 0) = 0 := by
      split_ifs with ha hb <;> simp_all
    rw [mul_assoc, h1, mul_assoc, h2]
    simp

lemma q_bound (x : basisIndex ℂ H ⊕ (basisIndex ℂ H × basisIndex ℂ H × Bool)) (n : ℕ) :
    |RCLike.re (⟪rb (s 0), effOp s x (rb (s 0))⟫_ℂ -
      ⟪rb (s (n + 1)), effOp s x (rb (s (n + 1)))⟫_ℂ)| ≤ 1 / (2 * ((n : ℝ) + 2)) := by
  have hne : s 0 ≠ s (n + 1) := fun h => by have := s.injective h; omega
  have hpos : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 2)) := by positivity
  rcases x with k | ⟨i, j, t⟩
  · rw [diag_inl, diag_inl]
    by_cases h0 : k = s 0
    · subst h0
      rw [if_pos rfl, if_neg hne, wt_s0 s]
      simp
      positivity
    · by_cases h1 : k = s (n + 1)
      · subst h1
        rw [if_neg (Ne.symm hne), if_pos rfl, wt_succ s n]
        have e : (1 / 2 + 0 - (1 / 2 + (((1 / ((n : ℝ) + 2)) / 2 : ℝ) : ℂ))) =
            ((-(1 / ((n : ℝ) + 2) / 2) : ℝ) : ℂ) := by push_cast; ring
        rw [e, RCLike.re_to_complex, Complex.ofReal_re, abs_neg,
          abs_of_nonneg (by positivity)]
        apply le_of_eq
        field_simp
      · rw [if_neg h0, if_neg h1]
        simp
        positivity
  · rw [diag_inr, diag_inr]
    simp
    positivity

lemma dM_bound (n : ℕ) :
    dM (Mset s) (pureSt (s 0)) (pureSt (s (n + 1))) ≤
      (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (1 / ((n : ℝ) + 2)) := by
  unfold dM
  gcongr
  unfold normM
  refine iSup₂_le (fun N hN => ?_)
  obtain ⟨x, rfl⟩ := hN
  refine (tv_two _ _ _ (rb (s 0)) (rb (s (n + 1))) ((rb).orthonormal.1 _)
    ((rb).orthonormal.1 _)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have := q_bound s x n
  have e : 2 * (1 / (2 * ((n : ℝ) + 2))) = 1 / ((n : ℝ) + 2) := by field_simp
  linarith

lemma traceDist_pure (a c : basisIndex ℂ H) (hac : a ≠ c) :
    traceDist (pureSt a) (pureSt c) = 1 := by
  unfold traceDist
  have hAB : rankOne ℂ (rb a) (rb a) * rankOne ℂ (rb c) (rb c) = 0 := by
    rw [mul_def, rankOne_comp_rankOne, ib, if_neg hac, zero_smul]
  have hBA : rankOne ℂ (rb c) (rb c) * rankOne ℂ (rb a) (rb a) = 0 := by
    rw [mul_def, rankOne_comp_rankOne, ib, if_neg (Ne.symm hac), zero_smul]
  show ENNReal.ofReal (modulusTraceNorm (rankOne ℂ (rb a) (rb a) - rankOne ℂ (rb c) (rb c)) / 2) = 1
  rw [traceNorm_sub_of_orth _ _ (isPos_rankOne_self _) (isPos_rankOne_self _) hAB hBA
    (hasSum_pure a) (hasSum_pure c)]
  norm_num

end Bounds

section Tomo

attribute [local instance] Classical.propDecidable

lemma hasSum_diag (ρ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) :
    HasSum (fun i => basisDiagonal referenceBasis ρ i) 1 := by
  have hP : ρ.IsPositive := (nonneg_iff_isPositive ρ).1 hρ.1
  have h := (Complex.hasSum_ofReal).2 (hasSum_re_diag ρ hρ)
  push_cast at h
  refine h.congr_fun (fun i => ?_)
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    exact (im_inner_self_of_sa ρ hP.isSelfAdjoint _)

lemma tr_Op3 (α β γ : ℂ) (u w u' w' : H) (ρ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) :
    tr (Op3 α β γ u w u' w' * ρ) =
      RCLike.re (α + β * ⟪ρ w, u⟫_ℂ + γ * ⟪ρ w', u'⟫_ℂ) := by
  have hP : ρ.IsPositive := (nonneg_iff_isPositive ρ).1 hρ.1
  have hρa : adjoint ρ = ρ := isSelfAdjoint_iff'.1 hP.isSelfAdjoint
  have h := (((hasSum_diag ρ hρ).mul_left α).add ((hasSum_rankOne_mul ρ u w).mul_left β)).add
    ((hasSum_rankOne_mul ρ u' w').mul_left γ)
  have h' : HasSum (fun i => basisDiagonal referenceBasis (Op3 α β γ u w u' w' * ρ) i)
      (α * 1 + β * ⟪adjoint ρ w, u⟫_ℂ + γ * ⟪adjoint ρ w', u'⟫_ℂ) := by
    refine h.congr_fun (fun i => ?_)
    simp only [basisDiagonal, Op3, add_mul, smul_mul_assoc, one_mul,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_right,
      inner_smul_right]
  unfold tr basisOperatorTrace
  rw [h'.tsum_eq, hρa, mul_one]
  rfl

lemma vec_eq_zero (v : H) (hv : ∀ i, ⟪rb i, v⟫_ℂ = 0) : v = 0 := by
  have h := (rb).hasSum_repr v
  have : (fun i => (rb).repr v i • rb i) = fun _ => 0 := by
    funext i; rw [HilbertBasis.repr_apply_apply, hv i, zero_smul]
  rw [this] at h
  exact h.unique hasSum_zero

lemma op_eq_zero (T : H →L[ℂ] H) (hT : ∀ i, T (rb i) = 0) : T = 0 := by
  ext x
  have h := ((rb).hasSum_repr x).mapL T
  have : (fun i => T ((rb).repr x i • rb i)) = fun _ => 0 := by
    funext i; rw [map_smul, hT i, smul_zero]
  rw [this] at h
  rw [ContinuousLinearMap.zero_apply]
  exact h.unique hasSum_zero

variable (s : ℕ ↪ basisIndex ℂ H)

lemma tomo : TomographicallyComplete (Mset s) := by
  intro ρ σ hstat
  have htr : ∀ x, tr (effOp s x * ρ.1) = tr (effOp s x * σ.1) := by
    intro x
    have h := hstat (twoOutcome (effOp s x) (effOp_effect s x).1 (effOp_effect s x).2) ⟨x, rfl⟩
      ({true} : Set Bool) (by exact (MeasurableSet.of_discrete : MeasurableSet ({true} : Set Bool)))
    have e : (twoOutcome (effOp s x) (effOp_effect s x).1 (effOp_effect s x).2).eff
        ({true} : Set Bool) = effOp s x := by
      simp [twoOutcome]
    rw [e] at h
    exact h
  have hρP : ρ.1.IsPositive := (nonneg_iff_isPositive _).1 ρ.2.1
  have hσP : σ.1.IsPositive := (nonneg_iff_isPositive _).1 σ.2.1
  have hρa : adjoint ρ.1 = ρ.1 := isSelfAdjoint_iff'.1 hρP.isSelfAdjoint
  have hσa : adjoint σ.1 = σ.1 := isSelfAdjoint_iff'.1 hσP.isSelfAdjoint
  -- conjugate symmetry of matrix elements
  have hconj : ∀ (τ : H →L[ℂ] H), adjoint τ = τ → ∀ i j,
      ⟪τ (rb i), rb j⟫_ℂ = (starRingEnd ℂ) ⟪τ (rb j), rb i⟫_ℂ := by
    intro τ hτ i j
    rw [inner_conj_symm, ← adjoint_inner_left, hτ]
  -- off-diagonal entries
  have hoff : ∀ i j, i ≠ j → ⟪ρ.1 (rb j), rb i⟫_ℂ = ⟪σ.1 (rb j), rb i⟫_ℂ := by
    intro i j hij
    have key : ∀ (τ : DensityOp H) (t : Bool), tr (effOp s (Sum.inr (i, j, t)) * τ.1) =
        1 / 2 + (zt t * ⟪τ.1 (rb j), rb i⟫_ℂ).re / 2 := by
      intro τ t
      have hτa : adjoint τ.1 = τ.1 :=
        isSelfAdjoint_iff'.1 ((nonneg_iff_isPositive _).1 τ.2.1).isSelfAdjoint
      simp only [effOp, if_neg hij]
      rw [tr_Op3 _ _ _ _ _ _ _ τ.1 τ.2, hconj τ.1 hτa i j]
      simp only [map_add, RCLike.re_to_complex, Complex.add_re, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
      norm_num
      ring
    have h1 := htr (Sum.inr (i, j, true))
    have h2 := htr (Sum.inr (i, j, false))
    rw [key ρ, key σ] at h1 h2
    simp only [zt, if_true, one_mul] at h1
    simp only [zt, Bool.false_eq_true, if_false, Complex.I_mul_re] at h2
    apply Complex.ext <;> linarith
  -- diagonal entries away from `s 0`
  have hdiag : ∀ k, k ≠ s 0 → ⟪ρ.1 (rb k), rb k⟫_ℂ = ⟪σ.1 (rb k), rb k⟫_ℂ := by
    intro k hk
    have key : ∀ (τ : DensityOp H), tr (effOp s (Sum.inl k) * τ.1) =
        1 / 2 + wt s k / 2 * (⟪τ.1 (rb k), rb k⟫_ℂ).re := by
      intro τ
      simp only [effOp]
      rw [tr_Op3 _ _ _ _ _ _ _ τ.1 τ.2]
      simp only [map_add, RCLike.re_to_complex, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_sub, Complex.zero_re]
      norm_num
    have h := htr (Sum.inl k)
    rw [key ρ, key σ] at h
    have hw := wt_pos s k hk
    have hre : (⟪ρ.1 (rb k), rb k⟫_ℂ).re = (⟪σ.1 (rb k), rb k⟫_ℂ).re := by
      have : wt s k / 2 * ((⟪ρ.1 (rb k), rb k⟫_ℂ).re - (⟪σ.1 (rb k), rb k⟫_ℂ).re) = 0 := by
        linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · linarith
      · linarith
    have him : ∀ (τ : H →L[ℂ] H), adjoint τ = τ → (⟪τ (rb k), rb k⟫_ℂ).im = 0 := by
      intro τ hτ
      rw [hconj τ hτ k k, Complex.conj_im]
      have := im_inner_self_of_sa τ (isSelfAdjoint_iff'.2 hτ) (rb k)
      rw [← inner_conj_symm, Complex.conj_im] at this
      linarith
    exact Complex.ext hre (by rw [him _ hρa, him _ hσa])
  -- the remaining diagonal entry, from the trace
  have hs0 : ⟪ρ.1 (rb (s 0)), rb (s 0)⟫_ℂ = ⟪σ.1 (rb (s 0)), rb (s 0)⟫_ℂ := by
    have hd : ∀ (τ : H →L[ℂ] H), adjoint τ = τ → ∀ k,
        basisDiagonal referenceBasis τ k = ⟪τ (rb k), rb k⟫_ℂ := by
      intro τ hτ k
      rw [basisDiagonal, ← adjoint_inner_left, hτ]
    have h := (hasSum_diag ρ.1 ρ.2).sub (hasSum_diag σ.1 σ.2)
    rw [sub_self] at h
    have h2 : HasSum (fun k => basisDiagonal referenceBasis ρ.1 k - basisDiagonal referenceBasis σ.1 k)
        (basisDiagonal referenceBasis ρ.1 (s 0) - basisDiagonal referenceBasis σ.1 (s 0)) := by
      apply hasSum_single (s 0)
      intro k hk
      rw [hd _ hρa, hd _ hσa, hdiag k hk, sub_self]
    have := h.unique h2
    rw [hd _ hρa, hd _ hσa] at this
    exact (sub_eq_zero.1 this.symm)
  have hall : ∀ i j, ⟪ρ.1 (rb j), rb i⟫_ℂ = ⟪σ.1 (rb j), rb i⟫_ℂ := by
    intro i j
    by_cases hij : i = j
    · subst hij
      by_cases h0 : i = s 0
      · subst h0; exact hs0
      · exact hdiag i h0
    · exact hoff i j hij
  apply Subtype.ext
  rw [← sub_eq_zero]
  apply op_eq_zero
  intro j
  apply vec_eq_zero
  intro i
  rw [ContinuousLinearMap.sub_apply, inner_sub_right, ← inner_conj_symm, ← inner_conj_symm (rb i),
    hall i j, sub_self]

end Tomo

end RemA3Aux

open AgainstProb RemA3Aux

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℂ H) :
    ∃ M : Set (POVM H), TomographicallyComplete M ∧
      topOf (dM M) ≠ topOf (traceDist (H := H)) := by
  have hι : Infinite (basisIndex ℂ H) := by
    by_contra hfin
    have : Finite (basisIndex ℂ H) := not_infinite_iff_finite.1 hfin
    haveI := Fintype.ofFinite (basisIndex ℂ H)
    exact hinf (Module.Finite.of_basis (rb (H := H)).toOrthonormalBasis.toBasis)
  set s := Infinite.natEmbedding (basisIndex ℂ H) with hs
  refine ⟨Mset s, tomo s, fun h => ?_⟩
  set ρ0 := pureSt (s 0) with hρ0
  have hU : IsOpen[topOf (traceDist (H := H))] {σ | traceDist ρ0 σ < 1} :=
    TopologicalSpace.GenerateOpen.basic _ ⟨ρ0, 1, one_pos, rfl⟩
  rw [← h] at hU
  have hmem : ρ0 ∈ {σ | traceDist ρ0 σ < 1} := by
    show traceDist ρ0 ρ0 < 1
    unfold traceDist
    rw [sub_self]
    simp [modulusTraceNorm, basisDiagonal, hilbertOperatorModulus, hilbertPositiveSqrt]
  obtain ⟨r, hr, hball⟩ := nhds_topOf (dM (Mset s)) (fun x y z => dM_triangle _ x y z) hU hmem
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hr.ne'
  have hle : (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (1 / ((n : ℝ) + 2)) ≤ (n : ℝ≥0∞)⁻¹ := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · have hn' : (0 : ℝ) < n := by exact_mod_cast h0
      have e : (n : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((n : ℝ)⁻¹) := by
        rw [ENNReal.ofReal_inv_of_pos hn', ENNReal.ofReal_natCast]
      rw [e]
      calc (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (1 / ((n : ℝ) + 2))
          ≤ 1 * ENNReal.ofReal (1 / ((n : ℝ) + 2)) := by
            gcongr; norm_num
        _ = ENNReal.ofReal (1 / ((n : ℝ) + 2)) := one_mul _
        _ ≤ ENNReal.ofReal ((n : ℝ)⁻¹) := by
            apply ENNReal.ofReal_le_ofReal
            rw [one_div]
            exact inv_anti₀ hn' (by linarith)
  have hmemn := hball (pureSt (s (n + 1))) (lt_of_le_of_lt ((dM_bound s n).trans hle) hn)
  have hne : s 0 ≠ s (n + 1) := fun h' => by have := s.injective h'; omega
  have hd : traceDist ρ0 (pureSt (s (n + 1))) = 1 := traceDist_pure _ _ hne
  have : traceDist ρ0 (pureSt (s (n + 1))) < 1 := hmemn
  rw [hd] at this
  exact lt_irrefl _ this

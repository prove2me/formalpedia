-- Prove2me | solution 1 for AgainstProb.remark_A_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:44:23.295802+00:00
-- url     : https://prove2.me/submissions/091b5cc0-9d13-4777-97c3-7e476765dc53

import Mathlib
import Definitions.hex_0c.hex_98.Def_AgainstProb_Decoding
import Definitions.hex_14.hex_93.Def_AgainstProb_Bipartite

open QAlgorithms.Papers.Independent.Next46.P02 Filter Topology MeasureTheory
open scoped ENNReal InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace RemA2Aux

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

section POVMBasics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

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

end POVMBasics

section PartA

lemma tr_add (X Y ρ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) :
    tr ((X + Y) * ρ) = tr (X * ρ) + tr (Y * ρ) := by
  have h := (hasSum_trace X ρ hρ).add (hasSum_trace Y ρ hρ)
  have h' : HasSum (fun i => basisDiagonal referenceBasis ((X + Y) * ρ) i)
      ((∑' j, ⟪CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j),
        X (CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j))⟫_ℂ) +
       (∑' j, ⟪CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j),
        Y (CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j))⟫_ℂ)) := by
    refine h.congr_fun (fun i => ?_)
    simp only [basisDiagonal, add_mul, ContinuousLinearMap.add_apply, inner_add_right]
  unfold tr basisOperatorTrace
  rw [h'.tsum_eq, (hasSum_trace X ρ hρ).tsum_eq, (hasSum_trace Y ρ hρ).tsum_eq, Complex.add_re]

lemma tr_smul (a : ℝ) (X ρ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) :
    tr ((a • X) * ρ) = a * tr (X * ρ) := by
  have h := (hasSum_trace X ρ hρ).mul_left (a : ℂ)
  have h' : HasSum (fun i => basisDiagonal referenceBasis ((a • X) * ρ) i)
      ((a : ℂ) * ∑' j, ⟪CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j),
        X (CFC.sqrt ρ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) j))⟫_ℂ) := by
    refine h.congr_fun (fun i => ?_)
    simp only [basisDiagonal, smul_mul_assoc, ContinuousLinearMap.smul_apply]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
    rfl
  unfold tr basisOperatorTrace
  rw [h'.tsum_eq, (hasSum_trace X ρ hρ).tsum_eq, Complex.re_ofReal_mul]

lemma tr_sub_op (X Y ρ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) :
    tr ((X - Y) * ρ) = tr (X * ρ) - tr (Y * ρ) := by
  have e : X - Y = X + (-1 : ℝ) • Y := by rw [neg_one_smul]; abel
  rw [e, tr_add _ _ _ hρ, tr_smul _ _ _ hρ]; ring

lemma tr_one (ρ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) : tr (1 * ρ) = 1 := by
  rw [one_mul]
  unfold tr
  rw [hρ.2.2]
  simp

lemma abs_tr_le (Y ρ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) : |tr (Y * ρ)| ≤ ‖Y‖ := by
  obtain ⟨-, -, -, hsumR⟩ := sqrt_facts ρ hρ
  set R := CFC.sqrt ρ
  set b := (referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H)
  have hs : Summable (fun j => ⟪R (b j), Y (R (b j))⟫_ℂ) := by
    refine Summable.of_norm_bounded (g := fun j => ‖Y‖ * ‖R (b j)‖ ^ 2)
      (hsumR.summable.mul_left _) (fun j => ?_)
    calc ‖⟪R (b j), Y (R (b j))⟫_ℂ‖ ≤ ‖R (b j)‖ * ‖Y (R (b j))‖ := norm_inner_le_norm _ _
      _ ≤ ‖R (b j)‖ * (‖Y‖ * ‖R (b j)‖) := by gcongr; exact Y.le_opNorm _
      _ = ‖Y‖ * ‖R (b j)‖ ^ 2 := by ring
  unfold tr basisOperatorTrace
  rw [(hasSum_trace Y ρ hρ).tsum_eq]
  calc |(∑' j, ⟪R (b j), Y (R (b j))⟫_ℂ).re| ≤ ‖∑' j, ⟪R (b j), Y (R (b j))⟫_ℂ‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ‖Y‖ * 1 := by
        refine tsum_of_norm_bounded ((hsumR.mul_left ‖Y‖)) (fun j => ?_)
        calc ‖⟪R (b j), Y (R (b j))⟫_ℂ‖ ≤ ‖R (b j)‖ * ‖Y (R (b j))‖ := norm_inner_le_norm _ _
          _ ≤ ‖R (b j)‖ * (‖Y‖ * ‖R (b j)‖) := by gcongr; exact Y.le_opNorm _
          _ = ‖Y‖ * ‖R (b j)‖ ^ 2 := by ring
    _ = ‖Y‖ := mul_one _

end PartA


section PartA2

attribute [local instance] Classical.propDecidable

lemma abs_eff_le_dM (M : Set (POVM H)) (N : POVM H) (hN : N ∈ M) (F : Set N.Ω)
    (hF : MeasurableSet F) (ρ σ : DensityOp H) :
    ENNReal.ofReal |tr (N.eff F * ρ.1) - tr (N.eff F * σ.1)| ≤ dM M ρ σ := by
  set μ := probRep N.toOpMeasure (ρ.1 - σ.1) with hμ
  have hμF : μ F = tr (N.eff F * ρ.1) - tr (N.eff F * σ.1) := by
    rw [hμ, probRep, tr_sub _ _ _ ρ.2 σ.2]
  have hc : N.eff Fᶜ = 1 - N.eff F := by
    rw [← eff_add_compl N hF]; abel_nf
  have hμFc : μ Fᶜ = -(tr (N.eff F * ρ.1) - tr (N.eff F * σ.1)) := by
    rw [hμ, probRep]
    show tr (N.eff Fᶜ * (ρ.1 - σ.1)) = _
    rw [tr_sub _ _ _ ρ.2 σ.2, hc, tr_sub_op _ _ _ ρ.2, tr_sub_op _ _ _ σ.2, tr_one _ ρ.2,
      tr_one _ σ.2]
    ring
  set G : Fin 2 → Set N.Ω := ![F, Fᶜ] with hG
  have hGm : (∀ i, MeasurableSet (G i)) ∧ Pairwise (Function.onFun Disjoint G) := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i
      · exact hF
      · exact hF.compl
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact disjoint_compl_right
      · exact disjoint_compl_left
      · exact absurd rfl hij
  have h1 := sum_le_tvNorm μ 2 G hGm
  rw [Fin.sum_univ_two] at h1
  simp only [hG, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  rw [hμF, hμFc, abs_neg] at h1
  have h2 : tvNorm μ ≤ normM M (ρ.1 - σ.1) :=
    le_iSup₂ (f := fun N (_ : N ∈ M) => tvNorm (probRep N.toOpMeasure (ρ.1 - σ.1))) N hN
  unfold dM
  calc ENNReal.ofReal |tr (N.eff F * ρ.1) - tr (N.eff F * σ.1)|
      = (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal |tr (N.eff F * ρ.1) - tr (N.eff F * σ.1)| +
          ENNReal.ofReal |tr (N.eff F * ρ.1) - tr (N.eff F * σ.1)|) := by
        rw [← two_mul, ← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
          one_mul]
    _ ≤ (1 / 2 : ℝ≥0∞) * normM M (ρ.1 - σ.1) := by gcongr; exact h1.trans h2

lemma tv_two' (E : H →L[ℂ] H) (h0 : 0 ≤ E) (h1 : E ≤ 1) (ρ σ : DensityOp H) :
    tvNorm (probRep (twoOutcome E h0 h1).toOpMeasure (ρ.1 - σ.1)) ≤
      ENNReal.ofReal (2 * |tr (E * ρ.1) - tr (E * σ.1)|) := by
  set q := tr (E * ρ.1) - tr (E * σ.1) with hq
  have hterm : ∀ G : Set Bool,
      |probRep (twoOutcome E h0 h1).toOpMeasure (ρ.1 - σ.1) G| ≤
        ((if true ∈ G then 1 else 0) + (if false ∈ G then 1 else 0)) * |q| := by
    intro G
    unfold probRep
    show |tr (((if true ∈ G then E else 0) + (if false ∈ G then 1 - E else 0)) * (ρ.1 - σ.1))| ≤ _
    rw [tr_sub _ _ _ ρ.2 σ.2, tr_add _ _ _ ρ.2, tr_add _ _ _ σ.2]
    by_cases ht : true ∈ G
    · by_cases hf : false ∈ G
      · simp only [ht, hf, if_true]
        rw [tr_sub_op _ _ _ ρ.2, tr_sub_op _ _ _ σ.2, tr_one _ ρ.2, tr_one _ σ.2]
        have e : tr (E * ρ.1) + (1 - tr (E * ρ.1)) - (tr (E * σ.1) + (1 - tr (E * σ.1))) = 0 := by
          ring
        rw [e, abs_zero]; positivity
      · simp only [ht, hf, if_true, if_false, zero_mul]
        have h0' : tr (0 : H →L[ℂ] H) = 0 := by simp [tr, basisOperatorTrace, basisDiagonal]
        rw [h0']
        have e : tr (E * ρ.1) + 0 - (tr (E * σ.1) + 0) = q := by rw [hq]; ring
        rw [e]; linarith [abs_nonneg q]
    · by_cases hf : false ∈ G
      · simp only [ht, hf, if_true, if_false, zero_mul]
        have h0' : tr (0 : H →L[ℂ] H) = 0 := by simp [tr, basisOperatorTrace, basisDiagonal]
        rw [h0', tr_sub_op _ _ _ ρ.2, tr_sub_op _ _ _ σ.2, tr_one _ ρ.2, tr_one _ σ.2]
        have e : 0 + (1 - tr (E * ρ.1)) - (0 + (1 - tr (E * σ.1))) = -q := by rw [hq]; ring
        rw [e, abs_neg]; linarith [abs_nonneg q]
      · simp only [ht, hf, if_false, zero_mul]
        have h0' : tr (0 : H →L[ℂ] H) = 0 := by simp [tr, basisOperatorTrace, basisDiagonal]
        rw [h0']; simp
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
  calc ∑ i, ENNReal.ofReal |probRep (twoOutcome E h0 h1).toOpMeasure (ρ.1 - σ.1) (G i)|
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

end PartA2


section PartA3

lemma span_bound (M : Set (POVM H)) (X : H →L[ℂ] H) (hX : X ∈ Submodule.span ℝ (effectsOf M)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ σ : DensityOp H,
      ENNReal.ofReal |tr (X * ρ.1) - tr (X * σ.1)| ≤ ENNReal.ofReal C * dM M ρ σ := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨N, hN, F, hF, rfl⟩ := hx
    exact ⟨1, zero_le_one, fun ρ σ => by
      rw [ENNReal.ofReal_one, one_mul]; exact abs_eff_le_dM M N hN F hF ρ σ⟩
  | zero =>
    refine ⟨0, le_refl _, fun ρ σ => ?_⟩
    have h0 : tr ((0 : H →L[ℂ] H) * ρ.1) = 0 := by simp [tr, basisOperatorTrace, basisDiagonal]
    have h0' : tr ((0 : H →L[ℂ] H) * σ.1) = 0 := by simp [tr, basisOperatorTrace, basisDiagonal]
    rw [h0, h0', sub_self, abs_zero, ENNReal.ofReal_zero]
    exact bot_le
  | add x y _ _ ihx ihy =>
    obtain ⟨C1, hC1, h1⟩ := ihx
    obtain ⟨C2, hC2, h2⟩ := ihy
    refine ⟨C1 + C2, add_nonneg hC1 hC2, fun ρ σ => ?_⟩
    rw [tr_add _ _ _ ρ.2, tr_add _ _ _ σ.2, ENNReal.ofReal_add hC1 hC2, add_mul]
    calc ENNReal.ofReal |tr (x * ρ.1) + tr (y * ρ.1) - (tr (x * σ.1) + tr (y * σ.1))|
        ≤ ENNReal.ofReal (|tr (x * ρ.1) - tr (x * σ.1)| + |tr (y * ρ.1) - tr (y * σ.1)|) := by
          apply ENNReal.ofReal_le_ofReal
          have e : tr (x * ρ.1) + tr (y * ρ.1) - (tr (x * σ.1) + tr (y * σ.1)) =
              (tr (x * ρ.1) - tr (x * σ.1)) + (tr (y * ρ.1) - tr (y * σ.1)) := by ring
          rw [e]; exact abs_add_le _ _
      _ ≤ ENNReal.ofReal |tr (x * ρ.1) - tr (x * σ.1)| +
          ENNReal.ofReal |tr (y * ρ.1) - tr (y * σ.1)| := ENNReal.ofReal_add_le
      _ ≤ _ := add_le_add (h1 ρ σ) (h2 ρ σ)
  | smul a x _ ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨|a| * C, mul_nonneg (abs_nonneg a) hC, fun ρ σ => ?_⟩
    rw [tr_smul _ _ _ ρ.2, tr_smul _ _ _ σ.2, ← mul_sub, abs_mul,
      ENNReal.ofReal_mul (abs_nonneg a), ENNReal.ofReal_mul (abs_nonneg a), mul_assoc]
    exact mul_le_mul' le_rfl (h ρ σ)

lemma dM_self (M : Set (POVM H)) (x : DensityOp H) : dM M x x = 0 := by
  have h0 : ∀ N : POVM H, tvNorm (probRep N.toOpMeasure 0) = 0 := by
    intro N
    apply le_antisymm _ bot_le
    unfold tvNorm
    refine iSup_le (fun n => iSup_le (fun F => iSup_le (fun _ => ?_)))
    have : ∀ i, probRep N.toOpMeasure 0 (F i) = 0 := by
      intro i; simp [probRep, tr, basisOperatorTrace, basisDiagonal]
    simp [this]
  unfold dM normM
  rw [sub_self]
  simp [h0]

lemma normM_mono {M M' : Set (POVM H)} (h : M ⊆ M') (A : H →L[ℂ] H) :
    normM M A ≤ normM M' A := by
  unfold normM
  exact biSup_mono (fun N hN => h hN)

lemma dM_mono {M M' : Set (POVM H)} (h : M ⊆ M') (x y : DensityOp H) :
    dM M x y ≤ dM M' x y := by
  unfold dM
  exact mul_le_mul' le_rfl (normM_mono h _)

end PartA3

end RemA2Aux

open AgainstProb RemA2Aux

theorem part_a {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : Set (POVM H))
    (hden : ∀ E : H →L[ℂ] H, 0 ≤ E → E ≤ 1 → FiniteDimensional ℂ (LinearMap.range (E : H →ₗ[ℂ] H)) →
        E ∈ closure (Submodule.span ℝ (effectsOf M) : Set (H →L[ℂ] H))) :
    ¬ Fragile M := by
  rintro ⟨E, h0, h1, hfin, hne⟩
  apply hne
  obtain ⟨N, hN⟩ : ∃ N : POVM H, N = twoOutcome E h0 h1 := ⟨_, rfl⟩
  rw [← hN]
  have htv : ∀ x y : DensityOp H, tvNorm (probRep N.toOpMeasure (x.1 - y.1)) ≤
      ENNReal.ofReal (2 * |tr (E * x.1) - tr (E * y.1)|) := by
    intro x y; rw [hN]; exact tv_two' E h0 h1 x y
  set d1 := dM M with hd1
  set d2 := dM (insert N M) with hd2
  have hle : ∀ x y, d1 x y ≤ d2 x y := fun x y => dM_mono (Set.subset_insert _ _) x y
  have hmax : ∀ x y, d2 x y ≤ max (ENNReal.ofReal |tr (E * x.1) - tr (E * y.1)|) (d1 x y) := by
    intro x y
    simp only [hd1, hd2, dM, normM]
    rw [iSup_insert]
    have hN : (1 / 2 : ℝ≥0∞) * tvNorm (probRep N.toOpMeasure (x.1 - y.1)) ≤
        ENNReal.ofReal |tr (E * x.1) - tr (E * y.1)| := by
      calc (1 / 2 : ℝ≥0∞) * tvNorm (probRep N.toOpMeasure (x.1 - y.1))
          ≤ (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (2 * |tr (E * x.1) - tr (E * y.1)|) := by
            gcongr; exact htv x y
        _ = ENNReal.ofReal |tr (E * x.1) - tr (E * y.1)| := by
            rw [ENNReal.ofReal_mul (by norm_num), ← mul_assoc, ENNReal.ofReal_ofNat, one_div,
              ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    rcases le_total (tvNorm (probRep N.toOpMeasure (x.1 - y.1)))
      (⨆ N' ∈ M, tvNorm (probRep N'.toOpMeasure (x.1 - y.1))) with h | h
    · rw [sup_eq_right.2 h]; exact le_max_right _ _
    · rw [sup_eq_left.2 h]; exact hN.trans (le_max_left _ _)
  have happrox : ∀ (x : DensityOp H) (s : ℝ), 0 < s → ∃ η : ℝ≥0∞, 0 < η ∧
      ∀ z, d1 x z < η → |tr (E * x.1) - tr (E * z.1)| < s := by
    intro x s hs
    obtain ⟨X, hX, hEX⟩ := Metric.mem_closure_iff.1 (hden E h0 h1 hfin) (s / 4) (by positivity)
    obtain ⟨C, hC0, hC⟩ := span_bound M X hX
    refine ⟨ENNReal.ofReal (s / (2 * (C + 1))), ENNReal.ofReal_pos.2 (by positivity),
      fun z hz => ?_⟩
    have hdist : ‖E - X‖ < s / 4 := by rw [← dist_eq_norm]; exact hEX
    have e1 := abs_tr_le (E - X) x.1 x.2
    have e2 := abs_tr_le (E - X) z.1 z.2
    have e3 : |tr (X * x.1) - tr (X * z.1)| ≤ C * (s / (2 * (C + 1))) := by
      have h := (hC x z).trans (mul_le_mul' le_rfl hz.le)
      rw [← ENNReal.ofReal_mul hC0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
      exact h
    have e4 : C * (s / (2 * (C + 1))) ≤ s / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    rw [tr_sub_op _ _ _ x.2] at e1
    rw [tr_sub_op _ _ _ z.2] at e2
    have := abs_le.1 e1
    have := abs_le.1 e2
    have := abs_le.1 e3
    rw [abs_lt]
    constructor <;> linarith
  apply le_antisymm
  · -- every `d2`-ball is `d1`-open
    apply le_generateFrom
    rintro U ⟨z, r, hr, rfl⟩
    rw [@isOpen_iff_forall_mem_open _ (topOf d1)]
    intro y hy
    have hy' : d2 z y < r := hy
    set s := r - d2 z y with hs
    have hspos : 0 < s := tsub_pos_of_lt hy'
    set s' := min s 1 with hs'
    have hs'pos : 0 < s' := lt_min hspos one_pos
    have hs'top : s' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    obtain ⟨η, hη, hηp⟩ := happrox y s'.toReal (ENNReal.toReal_pos hs'pos.ne' hs'top)
    refine ⟨{w | d1 y w < min η s'}, fun w hw => ?_,
      TopologicalSpace.GenerateOpen.basic _ ⟨y, _, lt_min hη hs'pos, rfl⟩, ?_⟩
    · have hw' : d1 y w < min η s' := hw
      have hA : ENNReal.ofReal |tr (E * y.1) - tr (E * w.1)| < s' := by
        have := hηp w (lt_of_lt_of_le hw' (min_le_left _ _))
        rw [← ENNReal.ofReal_toReal hs'top]
        exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hs'pos.ne' hs'top)).2 this
      have hB : d1 y w < s' := lt_of_lt_of_le hw' (min_le_right _ _)
      have hyw : d2 y w < s := lt_of_lt_of_le (lt_of_le_of_lt (hmax y w) (max_lt hA hB))
        (min_le_left _ _)
      show d2 z w < r
      have hne : d2 z y ≠ ⊤ := ne_top_of_lt hy'
      calc d2 z w ≤ d2 z y + d2 y w := dM_triangle _ y w z
        _ < d2 z y + s := ENNReal.add_lt_add_left hne hyw
        _ = r := add_tsub_cancel_of_le hy'.le
    · show d1 y y < min η s'
      rw [hd1, dM_self]; exact lt_min hη hs'pos
  · -- every `d1`-ball is `d2`-open
    apply le_generateFrom
    rintro U ⟨z, r, hr, rfl⟩
    rw [@isOpen_iff_forall_mem_open _ (topOf d2)]
    intro y hy
    have hy' : d1 z y < r := hy
    refine ⟨{w | d2 y w < r - d1 z y}, fun w hw => ?_,
      TopologicalSpace.GenerateOpen.basic _ ⟨y, _, tsub_pos_of_lt hy', rfl⟩, ?_⟩
    · have hw' : d2 y w < r - d1 z y := hw
      show d1 z w < r
      have hne : d1 z y ≠ ⊤ := ne_top_of_lt hy'
      calc d1 z w ≤ d1 z y + d1 y w := dM_triangle _ y w z
        _ ≤ d1 z y + d2 y w := add_le_add le_rfl (hle y w)
        _ < d1 z y + (r - d1 z y) := ENNReal.add_lt_add_left hne hw'
        _ = r := add_tsub_cancel_of_le hy'.le
    · show d2 y y < r - d1 z y
      rw [hd2, dM_self]; exact tsub_pos_of_lt hy'

namespace RemA2B

open AgainstProb ContinuousLinearMap InnerProductSpace

lemma l2_summable {ι : Type*} (x : lp (fun _ : ι => ℂ) 2) : Summable (fun q => ‖x q‖ ^ 2) := by
  have h := (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simpa using h

lemma l2_norm_sq {ι : Type*} (x : lp (fun _ : ι => ℂ) 2) : ‖x‖ ^ 2 = ∑' q, ‖x q‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
  simpa using h

/-- Row move `(S x)(a, b) = [a = i] x(k, b)`. -/
def rowFun (i k : ℕ) (x : L2NN) : ℕ × ℕ → ℂ := fun p => if p.1 = i then x (k, p.2) else 0

lemma rowFun_summable (i k : ℕ) (x : L2NN) : Summable (fun p => ‖rowFun i k x p‖ ^ 2) := by
  have hinj : Function.Injective (fun b : ℕ => (i, b)) := fun a b h => (Prod.mk.inj h).2
  rw [← hinj.summable_iff]
  · have h2 : Function.Injective (fun b : ℕ => (k, b)) := fun a b h => (Prod.mk.inj h).2
    have := (l2_summable x).comp_injective h2
    exact this.congr (fun b => by simp [rowFun])
  · intro p hp
    have : p.1 ≠ i := by
      intro h; apply hp; exact ⟨p.2, by rw [← h]⟩
    simp [rowFun, this]

lemma rowFun_tsum_le (i k : ℕ) (x : L2NN) : ∑' p, ‖rowFun i k x p‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hinj : Function.Injective (fun b : ℕ => (i, b)) := fun a b h => (Prod.mk.inj h).2
  have h2 : Function.Injective (fun b : ℕ => (k, b)) := fun a b h => (Prod.mk.inj h).2
  have e : ∑' p, ‖rowFun i k x p‖ ^ 2 = ∑' b, ‖x (k, b)‖ ^ 2 := by
    rw [← hinj.tsum_eq]
    · congr 1; funext b; simp [rowFun]
    · intro p hp
      by_contra hne
      apply hp
      have h1 : p.1 ≠ i := fun h => hne ⟨p.2, by rw [← h]⟩
      simp [rowFun, h1]
  rw [e, l2_norm_sq]
  exact tsum_comp_le_tsum_of_inj (l2_summable x) (fun _ => by positivity) h2

def rowMove (i k : ℕ) : L2NN →L[ℂ] L2NN :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨rowFun i k x, memℓp_gen (by simpa using rowFun_summable i k x)⟩
      map_add' := by
        intro x y; ext p; simp only [rowFun, lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' := by
        intro c x; ext p; simp only [rowFun, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; split_ifs <;> simp }
    1 (by
      intro x
      rw [one_mul]
      apply lp.norm_le_of_tsum_le (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (norm_nonneg x)
      simpa using rowFun_tsum_le i k x)

lemma rowMove_apply (i k : ℕ) (x : L2NN) (p : ℕ × ℕ) :
    rowMove i k x p = if p.1 = i then x (k, p.2) else 0 := rfl

/-- Column move `(C x)(a, b) = [b = j] x(a, l)`. -/
def colFun (j l : ℕ) (x : L2NN) : ℕ × ℕ → ℂ := fun p => if p.2 = j then x (p.1, l) else 0

lemma colFun_summable (j l : ℕ) (x : L2NN) : Summable (fun p => ‖colFun j l x p‖ ^ 2) := by
  have hinj : Function.Injective (fun a : ℕ => (a, j)) := fun a b h => (Prod.mk.inj h).1
  rw [← hinj.summable_iff]
  · have h2 : Function.Injective (fun a : ℕ => (a, l)) := fun a b h => (Prod.mk.inj h).1
    have := (l2_summable x).comp_injective h2
    exact this.congr (fun b => by simp [colFun])
  · intro p hp
    have : p.2 ≠ j := by
      intro h; apply hp; exact ⟨p.1, by rw [← h]⟩
    simp [colFun, this]

lemma colFun_tsum_le (j l : ℕ) (x : L2NN) : ∑' p, ‖colFun j l x p‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hinj : Function.Injective (fun a : ℕ => (a, j)) := fun a b h => (Prod.mk.inj h).1
  have h2 : Function.Injective (fun a : ℕ => (a, l)) := fun a b h => (Prod.mk.inj h).1
  have e : ∑' p, ‖colFun j l x p‖ ^ 2 = ∑' a, ‖x (a, l)‖ ^ 2 := by
    rw [← hinj.tsum_eq]
    · congr 1; funext b; simp [colFun]
    · intro p hp
      by_contra hne
      apply hp
      have h1 : p.2 ≠ j := fun h => hne ⟨p.1, by rw [← h]⟩
      simp [colFun, h1]
  rw [e, l2_norm_sq]
  exact tsum_comp_le_tsum_of_inj (l2_summable x) (fun _ => by positivity) h2

def colMove (j l : ℕ) : L2NN →L[ℂ] L2NN :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨colFun j l x, memℓp_gen (by simpa using colFun_summable j l x)⟩
      map_add' := by
        intro x y; ext p; simp only [colFun, lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' := by
        intro c x; ext p; simp only [colFun, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; split_ifs <;> simp }
    1 (by
      intro x
      rw [one_mul]
      apply lp.norm_le_of_tsum_le (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (norm_nonneg x)
      simpa using colFun_tsum_le j l x)

lemma colMove_apply (j l : ℕ) (x : L2NN) (p : ℕ × ℕ) :
    colMove j l x p = if p.2 = j then x (p.1, l) else 0 := rfl


lemma inner_e2 (a b : ℕ) (y : L2NN) : ⟪e2 a b, y⟫_ℂ = y (a, b) := by
  unfold e2
  rw [lp.inner_single_left]
  simp

lemma e2_apply (c d : ℕ) (p : ℕ × ℕ) : (e2 c d) p = if p = (c, d) then 1 else 0 := by
  unfold e2
  rw [lp.single_apply, Pi.single_apply]

lemma vec_ext (y z : L2NN) (h : ∀ a b, y (a, b) = z (a, b)) : y = z := by
  ext p
  exact h p.1 p.2

lemma op_ext (T T' : L2NN →L[ℂ] L2NN) (h : ∀ c d, T (e2 c d) = T' (e2 c d)) : T = T' := by
  refine ContinuousLinearMap.ext (fun x => ?_)
  have hs := lp.hasSum_single (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x
  have e : ∀ q : ℕ × ℕ, lp.single 2 q (x q) = x q • e2 q.1 q.2 := by
    intro q
    unfold e2
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  have h1 := hs.mapL T
  have h2 := hs.mapL T'
  simp only [e, map_smul] at h1 h2
  have h3 : (fun q : ℕ × ℕ => x q • T (e2 q.1 q.2)) = (fun q => x q • T' (e2 q.1 q.2)) := by
    funext q; rw [h q.1 q.2]
  rw [h3] at h1
  exact h1.unique h2

lemma rowMove_e2 (i k c d : ℕ) : rowMove i k (e2 c d) = if k = c then e2 i d else 0 := by
  apply vec_ext
  intro a b
  rw [rowMove_apply]
  by_cases hk : k = c
  · subst hk
    simp only [if_true, e2_apply, Prod.mk.injEq]
    by_cases ha : a = i <;> by_cases hb : b = d <;> simp [ha, hb]
  · simp only [hk, if_false, e2_apply, Prod.mk.injEq]
    split_ifs <;> simp_all

lemma colMove_e2 (j l c d : ℕ) : colMove j l (e2 c d) = if l = d then e2 c j else 0 := by
  apply vec_ext
  intro a b
  rw [colMove_apply]
  by_cases hl : l = d
  · subst hl
    simp only [if_true, e2_apply, Prod.mk.injEq]
    by_cases ha : a = c <;> by_cases hb : b = j <;> simp [ha, hb]
  · simp only [hl, if_false, e2_apply, Prod.mk.injEq]
    split_ifs <;> simp_all

/-- `|u⟩⟨u| ⊗ 1` for `u` supported in `range n`. -/
def Lop (n : ℕ) (u : ℕ → ℂ) : L2NN →L[ℂ] L2NN :=
  ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, (u i * (starRingEnd ℂ) (u k)) • rowMove i k

/-- `1 ⊗ |v⟩⟨v|` for `v` supported in `range n`. -/
def Rop (n : ℕ) (v : ℕ → ℂ) : L2NN →L[ℂ] L2NN :=
  ∑ j ∈ Finset.range n, ∑ l ∈ Finset.range n, (v j * (starRingEnd ℂ) (v l)) • colMove j l

/-- Support of a coefficient vector in `range n`. -/
def Supp (n : ℕ) (u : ℕ → ℂ) : Prop := ∀ i, n ≤ i → u i = 0

lemma Lop_e2 (n : ℕ) (u : ℕ → ℂ) (hu : Supp n u) (c d : ℕ) :
    Lop n u (e2 c d) = ∑ i ∈ Finset.range n, (u i * (starRingEnd ℂ) (u c)) • e2 i d := by
  unfold Lop
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
    rowMove_e2, smul_ite, smul_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_ite_eq']
  split_ifs with hc
  · rfl
  · have : u c = 0 := hu c (by simpa using hc)
    simp [this]

lemma Rop_e2 (n : ℕ) (v : ℕ → ℂ) (hv : Supp n v) (c d : ℕ) :
    Rop n v (e2 c d) = ∑ j ∈ Finset.range n, (v j * (starRingEnd ℂ) (v d)) • e2 c j := by
  unfold Rop
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
    colMove_e2, smul_ite, smul_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_ite_eq']
  split_ifs with hd
  · rfl
  · have : v d = 0 := hv d (by simpa using hd)
    simp [this]

lemma sum_range_supp (n : ℕ) (u : ℕ → ℂ) (hu : Supp n u) (f : ℕ → ℂ) (a : ℕ) :
    ∑ i ∈ Finset.range n, u i * f i * (if a = i then 1 else 0) = u a * f a := by
  by_cases ha : a < n
  · rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_range.2 ha) h
  · rw [hu a (by omega)]
    simp only [zero_mul]
    apply Finset.sum_eq_zero
    intro b hb
    have : a ≠ b := by intro h; subst h; exact ha (Finset.mem_range.1 hb)
    simp [this]

lemma mat_Lop (n : ℕ) (u : ℕ → ℂ) (hu : Supp n u) (a b c d : ℕ) :
    ⟪e2 a b, Lop n u (e2 c d)⟫_ℂ = u a * (starRingEnd ℂ) (u c) * (if b = d then 1 else 0) := by
  rw [Lop_e2 n u hu, inner_e2]
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, e2_apply,
    Prod.mk.injEq, smul_eq_mul]
  by_cases hb : b = d
  · simp only [hb, and_true, if_true, mul_one]
    have := sum_range_supp n u hu (fun _ => (starRingEnd ℂ) (u c)) a
    simpa using this
  · simp [hb]

lemma mat_Rop (n : ℕ) (v : ℕ → ℂ) (hv : Supp n v) (a b c d : ℕ) :
    ⟪e2 a b, Rop n v (e2 c d)⟫_ℂ = (if a = c then 1 else 0) * (v b * (starRingEnd ℂ) (v d)) := by
  rw [Rop_e2 n v hv, inner_e2]
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, e2_apply,
    Prod.mk.injEq, smul_eq_mul]
  by_cases ha : a = c
  · simp only [ha, true_and, if_true, one_mul]
    have := sum_range_supp n v hv (fun _ => (starRingEnd ℂ) (v d)) b
    simpa using this
  · simp [ha]


lemma op_eq_of_mat (T T' : L2NN →L[ℂ] L2NN)
    (h : ∀ a b c d, ⟪e2 a b, T (e2 c d)⟫_ℂ = ⟪e2 a b, T' (e2 c d)⟫_ℂ) : T = T' := by
  apply op_ext
  intro c d
  apply vec_ext
  intro a b
  rw [← inner_e2, ← inner_e2, h]

lemma sa_of_mat (T : L2NN →L[ℂ] L2NN)
    (h : ∀ a b c d, ⟪e2 a b, T (e2 c d)⟫_ℂ = (starRingEnd ℂ) ⟪e2 c d, T (e2 a b)⟫_ℂ) :
    adjoint T = T := by
  apply op_eq_of_mat
  intro a b c d
  rw [adjoint_inner_right, ← inner_conj_symm]
  exact (h a b c d).symm

lemma mat_comp_L (n : ℕ) (u : ℕ → ℂ) (hu : Supp n u) (S : L2NN →L[ℂ] L2NN) (a b c d : ℕ) :
    ⟪e2 a b, (S * Lop n u) (e2 c d)⟫_ℂ =
      ∑ i ∈ Finset.range n, u i * (starRingEnd ℂ) (u c) * ⟪e2 a b, S (e2 i d)⟫_ℂ := by
  rw [ContinuousLinearMap.mul_apply, Lop_e2 n u hu, map_sum, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, inner_smul_right]

lemma mat_comp_R (n : ℕ) (v : ℕ → ℂ) (hv : Supp n v) (S : L2NN →L[ℂ] L2NN) (a b c d : ℕ) :
    ⟪e2 a b, (S * Rop n v) (e2 c d)⟫_ℂ =
      ∑ j ∈ Finset.range n, v j * (starRingEnd ℂ) (v d) * ⟪e2 a b, S (e2 c j)⟫_ℂ := by
  rw [ContinuousLinearMap.mul_apply, Rop_e2 n v hv, map_sum, inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, inner_smul_right]

/-- Unit coefficient vector. -/
def Unit1 (n : ℕ) (u : ℕ → ℂ) : Prop := ∑ i ∈ Finset.range n, u i * (starRingEnd ℂ) (u i) = 1

lemma Lop_idem (n : ℕ) (u : ℕ → ℂ) (hu : Supp n u) (h1 : Unit1 n u) : Lop n u * Lop n u = Lop n u := by
  apply op_eq_of_mat
  intro a b c d
  rw [mat_comp_L n u hu, mat_Lop n u hu]
  simp only [mat_Lop n u hu]
  have e : ∀ i, u i * (starRingEnd ℂ) (u c) * (u a * (starRingEnd ℂ) (u i) * (if b = d then 1 else 0)) =
      (u a * (starRingEnd ℂ) (u c) * (if b = d then 1 else 0)) * (u i * (starRingEnd ℂ) (u i)) := by
    intro i; ring
  simp only [e]
  rw [← Finset.mul_sum, h1, mul_one]

lemma Rop_idem (n : ℕ) (v : ℕ → ℂ) (hv : Supp n v) (h1 : Unit1 n v) : Rop n v * Rop n v = Rop n v := by
  apply op_eq_of_mat
  intro a b c d
  rw [mat_comp_R n v hv, mat_Rop n v hv]
  simp only [mat_Rop n v hv]
  have e : ∀ j, v j * (starRingEnd ℂ) (v d) * ((if a = c then 1 else 0) * (v b * (starRingEnd ℂ) (v j))) =
      ((if a = c then 1 else 0) * (v b * (starRingEnd ℂ) (v d))) * (v j * (starRingEnd ℂ) (v j)) := by
    intro j; ring
  simp only [e]
  rw [← Finset.mul_sum, h1, mul_one]

lemma Lop_sa (n : ℕ) (u : ℕ → ℂ) (hu : Supp n u) : adjoint (Lop n u) = Lop n u := by
  apply sa_of_mat
  intro a b c d
  rw [mat_Lop n u hu, mat_Lop n u hu]
  simp only [map_mul, Complex.conj_conj, apply_ite (starRingEnd ℂ), map_one, map_zero]
  by_cases h : b = d
  · subst h; simp; ring
  · simp [h, Ne.symm h]

lemma Rop_sa (n : ℕ) (v : ℕ → ℂ) (hv : Supp n v) : adjoint (Rop n v) = Rop n v := by
  apply sa_of_mat
  intro a b c d
  rw [mat_Rop n v hv, mat_Rop n v hv]
  simp only [map_mul, Complex.conj_conj, apply_ite (starRingEnd ℂ), map_one, map_zero]
  by_cases h : a = c
  · subst h; simp; ring
  · simp [h, Ne.symm h]

lemma mat_LR (n : ℕ) (u v : ℕ → ℂ) (hu : Supp n u) (hv : Supp n v) (a b c d : ℕ) :
    ⟪e2 a b, (Lop n u * Rop n v) (e2 c d)⟫_ℂ =
      u a * (starRingEnd ℂ) (u c) * (v b * (starRingEnd ℂ) (v d)) := by
  rw [mat_comp_R n v hv]
  simp only [mat_Lop n u hu]
  have := sum_range_supp n v hv (fun _ => (starRingEnd ℂ) (v d) * (u a * (starRingEnd ℂ) (u c))) b
  rw [show (∑ j ∈ Finset.range n, v j * (starRingEnd ℂ) (v d) *
      (u a * (starRingEnd ℂ) (u c) * (if b = j then 1 else 0))) =
      ∑ j ∈ Finset.range n, v j * ((starRingEnd ℂ) (v d) * (u a * (starRingEnd ℂ) (u c))) *
        (if b = j then 1 else 0) from Finset.sum_congr rfl (fun j _ => by ring)]
  rw [this]; ring

lemma mat_RL (n : ℕ) (u v : ℕ → ℂ) (hu : Supp n u) (hv : Supp n v) (a b c d : ℕ) :
    ⟪e2 a b, (Rop n v * Lop n u) (e2 c d)⟫_ℂ =
      u a * (starRingEnd ℂ) (u c) * (v b * (starRingEnd ℂ) (v d)) := by
  rw [mat_comp_L n u hu]
  simp only [mat_Rop n v hv]
  have := sum_range_supp n u hu (fun _ => (starRingEnd ℂ) (u c) * (v b * (starRingEnd ℂ) (v d))) a
  rw [show (∑ i ∈ Finset.range n, u i * (starRingEnd ℂ) (u c) *
      ((if a = i then 1 else 0) * (v b * (starRingEnd ℂ) (v d)))) =
      ∑ i ∈ Finset.range n, u i * ((starRingEnd ℂ) (u c) * (v b * (starRingEnd ℂ) (v d))) *
        (if a = i then 1 else 0) from Finset.sum_congr rfl (fun i _ => by ring)]
  rw [this]; ring

lemma LR_comm (n : ℕ) (u v : ℕ → ℂ) (hu : Supp n u) (hv : Supp n v) :
    Lop n u * Rop n v = Rop n v * Lop n u := by
  apply op_eq_of_mat
  intro a b c d
  rw [mat_LR n u v hu hv, mat_RL n u v hu hv]


section Povm

lemma proj_nonneg (T : L2NN →L[ℂ] L2NN) (hsa : adjoint T = T) (hid : T * T = T) : 0 ≤ T := by
  apply (nonneg_iff_isPositive T).2
  have h := isPositive_adjoint_comp_self T
  rw [hsa] at h
  have e : T ∘L T = T := hid
  rwa [e] at h

lemma proj_mul (P Q : L2NN →L[ℂ] L2NN) (hP : adjoint P = P) (hP2 : P * P = P)
    (hQ : adjoint Q = Q) (hQ2 : Q * Q = Q) (hc : P * Q = Q * P) :
    adjoint (P * Q) = P * Q ∧ (P * Q) * (P * Q) = P * Q := by
  constructor
  · rw [mul_def, adjoint_comp, hP, hQ, ← mul_def]; exact hc.symm
  · calc P * Q * (P * Q) = P * (Q * P) * Q := by noncomm_ring
      _ = P * (P * Q) * Q := by rw [hc]
      _ = (P * P) * (Q * Q) := by noncomm_ring
      _ = P * Q := by rw [hP2, hQ2]

lemma proj_compl (P : L2NN →L[ℂ] L2NN) (hP : adjoint P = P) (hP2 : P * P = P) :
    adjoint (1 - P) = 1 - P ∧ (1 - P) * (1 - P) = 1 - P := by
  constructor
  · rw [map_sub, hP, adjoint_one]
  · calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP2]; abel

variable (n : ℕ) (u v : ℕ → ℂ)

/-- The two local operators `L_a`, `R_b`. -/
def Lb (a : Bool) : L2NN →L[ℂ] L2NN := if a then Lop n u else 1 - Lop n u
def Rb (b : Bool) : L2NN →L[ℂ] L2NN := if b then Rop n v else 1 - Rop n v

lemma Lb_proj (hu : Supp n u) (h1 : Unit1 n u) (a : Bool) :
    adjoint (Lb n u a) = Lb n u a ∧ Lb n u a * Lb n u a = Lb n u a := by
  cases a
  · exact proj_compl _ (Lop_sa n u hu) (Lop_idem n u hu h1)
  · exact ⟨Lop_sa n u hu, Lop_idem n u hu h1⟩

lemma Rb_proj (hv : Supp n v) (h1 : Unit1 n v) (b : Bool) :
    adjoint (Rb n v b) = Rb n v b ∧ Rb n v b * Rb n v b = Rb n v b := by
  cases b
  · exact proj_compl _ (Rop_sa n v hv) (Rop_idem n v hv h1)
  · exact ⟨Rop_sa n v hv, Rop_idem n v hv h1⟩

lemma LbRb_comm (hu : Supp n u) (hv : Supp n v) (a b : Bool) :
    Lb n u a * Rb n v b = Rb n v b * Lb n u a := by
  have hC : Commute (Lop n u) (Rop n v) := LR_comm n u v hu hv
  have hL : ∀ a, Commute (Lb n u a) (Rop n v) := by
    intro a; cases a
    · exact (Commute.one_left _).sub_left hC
    · exact hC
  have hR : ∀ a b, Commute (Lb n u a) (Rb n v b) := by
    intro a b; cases b
    · exact (Commute.one_right _).sub_right (hL a)
    · exact hL a
  exact (hR a b).eq

lemma T_nonneg (hu : Supp n u) (hv : Supp n v) (h1u : Unit1 n u) (h1v : Unit1 n v) (a b : Bool) :
    0 ≤ Lb n u a * Rb n v b := by
  obtain ⟨hs, hi⟩ := proj_mul _ _ (Lb_proj n u hu h1u a).1 (Lb_proj n u hu h1u a).2
    (Rb_proj n v hv h1v b).1 (Rb_proj n v hv h1v b).2 (LbRb_comm n u v hu hv a b)
  exact proj_nonneg _ hs hi

open Classical in
/-- The product POVM of the two-outcome measurements `{|u⟩⟨u|, 1 − |u⟩⟨u|}` and
`{|v⟩⟨v|, 1 − |v⟩⟨v|}`. -/
def Nprod (hu : Supp n u) (hv : Supp n v) (h1u : Unit1 n u) (h1v : Unit1 n v) : POVM L2NN where
  Ω := Bool × Bool
  eff F := ∑ ω ∈ Finset.univ.filter (· ∈ F), Lb n u ω.1 * Rb n v ω.2
  eff_nonmeas F hF := absurd (Set.toFinite F).measurableSet hF
  eff_nonneg F := Finset.sum_nonneg (fun ω _ => T_nonneg n u v hu hv h1u h1v ω.1 ω.2)
  eff_univ := by
    rw [Finset.sum_filter]
    simp only [Set.mem_univ, if_true]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [Lb, Rb, if_true, Bool.false_eq_true, if_false]
    noncomm_ring
  sigma_additive x := by
    refine ⟨∑ ω : Bool × Bool, ENNReal.ofReal (RCLike.re ⟪x, (Lb n u ω.1 * Rb n v ω.2) x⟫_ℂ) •
      Measure.dirac ω, fun F hF => ?_⟩
    rw [Measure.coe_finset_sum, Finset.sum_apply]
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hF]
    rw [ContinuousLinearMap.coe_sum', Finset.sum_apply, inner_sum, map_sum,
      ENNReal.ofReal_sum_of_nonneg]
    · rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases hω : ω ∈ F
      · simp [hω]
      · simp [hω]
    · intro ω _
      have := ((nonneg_iff_isPositive _).1 (T_nonneg n u v hu hv h1u h1v ω.1 ω.2)).re_inner_nonneg_right x
      exact this

end Povm


section Mem

lemma inner_e1 (i : ℕ) (y : L2N) : ⟪e1 i, y⟫_ℂ = y i := by
  unfold e1
  rw [lp.inner_single_left]
  simp

lemma e1_apply (k i : ℕ) : (e1 k) i = if i = k then 1 else 0 := by
  unfold e1
  rw [lp.single_apply, Pi.single_apply]

/-- The vector `Σ_{i<n} u_i e_i` in `ℓ²(ℕ)`. -/
def uvec (n : ℕ) (u : ℕ → ℂ) : L2N := ∑ i ∈ Finset.range n, u i • e1 i

lemma uvec_apply (n : ℕ) (u : ℕ → ℂ) (hu : Supp n u) (a : ℕ) : uvec n u a = u a := by
  unfold uvec
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, e1_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (hu a (by simpa using h)).symm

lemma uvec_norm (n : ℕ) (u : ℕ → ℂ) (hu : Supp n u) (h1 : Unit1 n u) : ‖uvec n u‖ = 1 := by
  have h : ⟪uvec n u, uvec n u⟫_ℂ = 1 := by
    nth_rewrite 1 [uvec]
    rw [sum_inner]
    simp only [inner_smul_left, inner_e1, uvec_apply n u hu]
    rw [← h1]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h2 : ‖uvec n u‖ ^ 2 = 1 := by
    have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (uvec n u)
    rw [h] at this
    have h3 : ((‖uvec n u‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [Complex.ofReal_pow]; exact this.symm
    exact_mod_cast h3
  have := norm_nonneg (uvec n u)
  nlinarith

lemma rk_nonneg (w : L2N) : 0 ≤ rankOne ℂ w w := by
  apply (nonneg_iff_isPositive _).2
  refine ⟨?_, fun x => ?_⟩
  · have : IsSelfAdjoint (rankOne ℂ w w) := by
      rw [isSelfAdjoint_iff', adjoint_rankOne]
    exact this.isSymmetric
  · rw [reApplyInnerSelf_apply, rankOne_apply, inner_smul_left]
    rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    positivity

lemma rk_le_one (w : L2N) (hw : ‖w‖ = 1) : rankOne ℂ w w ≤ 1 := by
  rw [ContinuousLinearMap.le_def]
  have hsa : IsSelfAdjoint (rankOne ℂ w w) :=
    ((nonneg_iff_isPositive _).1 (rk_nonneg w)).isSelfAdjoint
  have h1sa : IsSelfAdjoint (1 : L2N →L[ℂ] L2N) := star_one _
  refine ⟨(h1sa.sub hsa).isSymmetric, fun x => ?_⟩
  rw [reApplyInnerSelf_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    inner_sub_left, map_sub, inner_self_eq_norm_sq, rankOne_apply, inner_smul_left,
    RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have := norm_inner_le_norm (𝕜 := ℂ) w x
  rw [hw, one_mul] at this
  have h0 := norm_nonneg (⟪w, x⟫_ℂ)
  nlinarith

/-- Matrix entries of the local effects. -/
def mE (n : ℕ) (u : ℕ → ℂ) (a : Bool) (i k : ℕ) : ℂ :=
  if a then u i * (starRingEnd ℂ) (u k) else (if i = k then 1 else 0) - u i * (starRingEnd ℂ) (u k)

lemma mat_T (n : ℕ) (u v : ℕ → ℂ) (hu : Supp n u) (hv : Supp n v) (a b : Bool) (i j k l : ℕ) :
    ⟪e2 i j, (Lb n u a * Rb n v b) (e2 k l)⟫_ℂ = mE n u a i k * mE n v b j l := by
  have hid : ⟪e2 i j, e2 k l⟫_ℂ = (if i = k then 1 else 0) * (if j = l then 1 else 0) := by
    rw [inner_e2, e2_apply]
    by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp [h1, h2]
  cases a <;> cases b <;> simp only [Lb, Rb, mE, Bool.false_eq_true, if_true, if_false]
  · rw [show (1 - Lop n u) * (1 - Rop n v) = 1 - Lop n u - Rop n v + Lop n u * Rop n v by
      noncomm_ring]
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.sub_apply, inner_add_right, inner_sub_right, inner_sub_right,
      ContinuousLinearMap.one_apply, hid, mat_Lop n u hu, mat_Rop n v hv, mat_LR n u v hu hv]
    ring
  · rw [sub_mul, one_mul, ContinuousLinearMap.sub_apply, inner_sub_right, mat_Rop n v hv,
      mat_LR n u v hu hv]
    ring
  · rw [mul_sub, mul_one, ContinuousLinearMap.sub_apply, inner_sub_right, mat_Lop n u hu,
      mat_LR n u v hu hv]
    ring
  · rw [mat_LR n u v hu hv]

open Classical in
lemma mat_two (n : ℕ) (u : ℕ → ℂ) (hu : Supp n u) (h1 : Unit1 n u) (FA : Set Bool) (i k : ℕ) :
    ⟪e1 i, (twoOutcome (rankOne ℂ (uvec n u) (uvec n u)) (rk_nonneg _)
      (rk_le_one _ (uvec_norm n u hu h1))).eff FA (e1 k)⟫_ℂ =
      (if true ∈ FA then mE n u true i k else 0) + (if false ∈ FA then mE n u false i k else 0) := by
  have hR : ⟪e1 i, rankOne ℂ (uvec n u) (uvec n u) (e1 k)⟫_ℂ = u i * (starRingEnd ℂ) (u k) := by
    rw [rankOne_apply, inner_smul_right, inner_e1, ← inner_conj_symm, inner_e1, uvec_apply n u hu,
      uvec_apply n u hu]
    ring
  have hI : ⟪e1 i, e1 k⟫_ℂ = if i = k then 1 else 0 := by rw [inner_e1, e1_apply]
  show ⟪e1 i, ((if true ∈ FA then rankOne ℂ (uvec n u) (uvec n u) else 0) +
    (if false ∈ FA then 1 - rankOne ℂ (uvec n u) (uvec n u) else 0)) (e1 k)⟫_ℂ = _
  by_cases ht : true ∈ FA <;> by_cases hf : false ∈ FA <;>
    simp only [ht, hf, if_true, if_false, mE, Bool.false_eq_true, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.zero_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      inner_add_right, inner_zero_right, inner_sub_right, hR, hI, add_zero, zero_add]

lemma Nprod_mem (n : ℕ) (u v : ℕ → ℂ) (hu : Supp n u) (hv : Supp n v) (h1u : Unit1 n u)
    (h1v : Unit1 n v) : Nprod n u v hu hv h1u h1v ∈ prodPOVMs := by
  classical
  refine ⟨twoOutcome (rankOne ℂ (uvec n u) (uvec n u)) (rk_nonneg _)
      (rk_le_one _ (uvec_norm n u hu h1u)),
    twoOutcome (rankOne ℂ (uvec n v) (uvec n v)) (rk_nonneg _)
      (rk_le_one _ (uvec_norm n v hv h1v)),
    MeasurableEquiv.refl (Bool × Bool), fun (FA : Set Bool) (FB : Set Bool) _ _ => ?_⟩
  intro i j k l
  refine (?_ : _ = _).trans (congrArg₂ (· * ·) (mat_two n u hu h1u FA i k)
    (mat_two n v hv h1v FB j l)).symm
  have hE : (Nprod n u v hu hv h1u h1v).eff (⇑(MeasurableEquiv.refl (Bool × Bool)) ⁻¹' (FA ×ˢ FB)) =
      ∑ ω ∈ @Finset.filter _ (· ∈ FA ×ˢ FB) (fun ω => Classical.propDecidable _)
        (Finset.univ : Finset (Bool × Bool)), Lb n u ω.1 * Rb n v ω.2 := rfl
  refine (congrArg (fun T : L2NN →L[ℂ] L2NN => ⟪e2 i j, T (e2 k l)⟫_ℂ) hE).trans ?_
  rw [ContinuousLinearMap.coe_sum', Finset.sum_apply, inner_sum, Finset.sum_filter]
  simp only [mat_T n u v hu hv, Set.mem_prod]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  by_cases ht : true ∈ FA <;> by_cases hf : false ∈ FA <;> by_cases ht' : true ∈ FB <;>
    by_cases hf' : false ∈ FB <;> simp [ht, hf, ht', hf'] <;> ring

end Mem


section Span

lemma T_mem (n : ℕ) (u v : ℕ → ℂ) (hu : Supp n u) (hv : Supp n v) (h1u : Unit1 n u)
    (h1v : Unit1 n v) : Lop n u * Rop n v ∈ effectsOf prodPOVMs := by
  classical
  refine ⟨Nprod n u v hu hv h1u h1v, Nprod_mem n u v hu hv h1u h1v, ({(true, true)} : Set (Bool × Bool)),
    by exact (Set.toFinite ({(true, true)} : Set (Bool × Bool))).measurableSet, ?_⟩
  show Lop n u * Rop n v = ∑ ω ∈ @Finset.filter _ (· ∈ ({(true, true)} : Set (Bool × Bool)))
    (fun ω => Classical.propDecidable _) (Finset.univ : Finset (Bool × Bool)), Lb n u ω.1 * Rb n v ω.2
  rw [Finset.sum_filter]
  simp only [Set.mem_singleton_iff]
  rw [Finset.sum_ite_eq' Finset.univ (true, true)]
  simp [Lb, Rb]

/-- `δ_i` as a coefficient vector. -/
def dl (i : ℕ) : ℕ → ℂ := fun a => if a = i then 1 else 0

/-- `1/√2`. -/
def c0 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

lemma c0_sq : c0 * (starRingEnd ℂ) c0 = 1 / 2 := by
  unfold c0
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast; ring

/-- The four vectors of the decomposition of `|i⟩⟨k|`. -/
def vec (i k : ℕ) (α : Fin 4) : ℕ → ℂ :=
  if i = k then dl i else
    match α with
    | 0 => fun a => c0 * (dl i a + dl k a)
    | 1 => fun a => c0 * (dl i a + Complex.I * dl k a)
    | 2 => dl i
    | 3 => dl k

def coef (i k : ℕ) (α : Fin 4) : ℂ :=
  if i = k then (if α = 0 then 1 else 0) else
    match α with
    | 0 => 1
    | 1 => Complex.I
    | 2 => -(1 + Complex.I) / 2
    | 3 => -(1 + Complex.I) / 2

lemma vec_supp (n i k : ℕ) (hi : i < n) (hk : k < n) (α : Fin 4) : Supp n (vec i k α) := by
  intro a ha
  have h1 : a ≠ i := by omega
  have h2 : a ≠ k := by omega
  unfold vec
  split_ifs
  · simp [dl, h1]
  · fin_cases α <;> simp [dl, h1, h2]

lemma dl_unit (n i : ℕ) (hi : i < n) : Unit1 n (dl i) := by
  unfold Unit1 dl
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_range.2 hi) h

lemma sum_dl (n i k : ℕ) (hi : i < n) :
    ∑ a ∈ Finset.range n, dl i a * (starRingEnd ℂ) (dl k a) = if i = k then 1 else 0 := by
  rw [Finset.sum_eq_single i]
  · by_cases h : i = k
    · subst h; simp [dl]
    · simp [dl, h, Ne.symm h]
  · intro b _ hb; simp [dl, hb]
  · intro h; exact absurd (Finset.mem_range.2 hi) h

lemma vec_unit (n i k : ℕ) (hi : i < n) (hk : k < n) (α : Fin 4) : Unit1 n (vec i k α) := by
  unfold vec
  split_ifs with hik
  · exact dl_unit n i hi
  · have hik' : k ≠ i := Ne.symm hik
    fin_cases α
    · unfold Unit1
      have e : ∀ a, c0 * (dl i a + dl k a) * (starRingEnd ℂ) (c0 * (dl i a + dl k a)) =
          (c0 * (starRingEnd ℂ) c0) * (dl i a * (starRingEnd ℂ) (dl i a) +
            dl i a * (starRingEnd ℂ) (dl k a) + dl k a * (starRingEnd ℂ) (dl i a) +
            dl k a * (starRingEnd ℂ) (dl k a)) := by
        intro a; rw [map_mul, map_add]; ring
      simp only [Fin.zero_eta, e, c0_sq, ← Finset.mul_sum, Finset.sum_add_distrib,
        sum_dl n i k hi, sum_dl n i i hi, sum_dl n k i hk, sum_dl n k k hk, hik, hik', if_true,
        if_false]
      norm_num
    · unfold Unit1
      have e : ∀ a, c0 * (dl i a + Complex.I * dl k a) *
          (starRingEnd ℂ) (c0 * (dl i a + Complex.I * dl k a)) =
          (c0 * (starRingEnd ℂ) c0) * (dl i a * (starRingEnd ℂ) (dl i a) +
            (-Complex.I) * (dl i a * (starRingEnd ℂ) (dl k a)) +
            Complex.I * (dl k a * (starRingEnd ℂ) (dl i a)) +
            dl k a * (starRingEnd ℂ) (dl k a)) := by
        intro a
        rw [map_mul, map_add, map_mul, Complex.conj_I]
        ring_nf
        rw [Complex.I_sq]; ring
      simp only [Fin.mk_one, e, c0_sq, ← Finset.mul_sum, Finset.sum_add_distrib,
        sum_dl n i k hi, sum_dl n i i hi, sum_dl n k i hk, sum_dl n k k hk, hik, hik', if_true,
        if_false]
      norm_num
    · exact dl_unit n i hi
    · exact dl_unit n k hk

lemma scalar_decomp (i k a c : ℕ) :
    ∑ α : Fin 4, coef i k α * (vec i k α a * (starRingEnd ℂ) (vec i k α c)) =
      (if a = i then 1 else 0) * (if c = k then 1 else 0) := by
  have hc := c0_sq
  by_cases hik : i = k
  · subst hik
    simp only [coef, vec, if_true, Fin.sum_univ_four]
    simp [dl]
  · simp only [coef, vec, hik, if_false, Fin.sum_univ_four, Fin.isValue]
    have e1 : ∀ x y : ℂ, c0 * x * (starRingEnd ℂ) (c0 * y) = (c0 * (starRingEnd ℂ) c0) *
        (x * (starRingEnd ℂ) y) := by intro x y; rw [map_mul]; ring
    simp only [e1, hc]
    by_cases ha : a = i <;> by_cases ha' : a = k <;> by_cases hc' : c = i <;> by_cases hc'' : c = k <;>
      simp_all [dl] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

end Span


section Span2

lemma LR_sa (n : ℕ) (u v : ℕ → ℂ) (hu : Supp n u) (hv : Supp n v) :
    adjoint (Lop n u * Rop n v) = Lop n u * Rop n v := by
  rw [mul_def, adjoint_comp, Lop_sa n u hu, Rop_sa n v hv, ← mul_def]
  exact (LR_comm n u v hu hv).symm

lemma G_decomp (n i j k l : ℕ) (hi : i < n) (hj : j < n) (hk : k < n) (hl : l < n) :
    rankOne ℂ (e2 i j) (e2 k l) = ∑ α : Fin 4, ∑ β : Fin 4,
      (coef i k α * coef j l β) • (Lop n (vec i k α) * Rop n (vec j l β)) := by
  apply op_eq_of_mat
  intro a b c d
  rw [rankOne_apply, inner_smul_right, inner_e2, inner_e2, e2_apply, e2_apply]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
    inner_sum, inner_smul_right]
  simp only [mat_LR n _ _ (vec_supp n i k hi hk _) (vec_supp n j l hj hl _)]
  have h := congrArg₂ (· * ·) (scalar_decomp i k a c) (scalar_decomp j l b d)
  rw [Finset.sum_mul_sum] at h
  have e : ∀ α β, coef i k α * coef j l β * (vec i k α a * (starRingEnd ℂ) (vec i k α c) *
      (vec j l β b * (starRingEnd ℂ) (vec j l β d))) =
      coef i k α * (vec i k α a * (starRingEnd ℂ) (vec i k α c)) *
      (coef j l β * (vec j l β b * (starRingEnd ℂ) (vec j l β d))) := by intros; ring
  simp only [e]
  rw [h]
  simp only [Prod.mk.injEq]
  by_cases h1 : a = i <;> by_cases h2 : b = j <;> by_cases h3 : c = k <;> by_cases h4 : d = l <;>
    simp [h1, h2, h3, h4] <;> omega

/-- The real span of the effects of `M⊗`. -/
abbrev Vspan : Submodule ℝ (L2NN →L[ℂ] L2NN) := Submodule.span ℝ (effectsOf prodPOVMs)

lemma herm_mem (n i j k l : ℕ) (hi : i < n) (hj : j < n) (hk : k < n) (hl : l < n) (c : ℂ) :
    c • rankOne ℂ (e2 i j) (e2 k l) + (starRingEnd ℂ c) • rankOne ℂ (e2 k l) (e2 i j) ∈ Vspan := by
  have hG := G_decomp n i j k l hi hj hk hl
  have hG' : rankOne ℂ (e2 k l) (e2 i j) = ∑ α : Fin 4, ∑ β : Fin 4,
      (starRingEnd ℂ (coef i k α * coef j l β)) • (Lop n (vec i k α) * Rop n (vec j l β)) := by
    rw [← adjoint_rankOne, hG, map_sum]
    apply Finset.sum_congr rfl; intro α _
    rw [map_sum]
    apply Finset.sum_congr rfl; intro β _
    rw [map_smulₛₗ, LR_sa n _ _ (vec_supp n i k hi hk α) (vec_supp n j l hj hl β)]
  rw [hG, hG', Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Submodule.sum_mem
  intro α _
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Submodule.sum_mem
  intro β _
  rw [smul_smul, smul_smul, ← add_smul]
  have hT := T_mem n (vec i k α) (vec j l β) (vec_supp n i k hi hk α) (vec_supp n j l hj hl β)
    (vec_unit n i k hi hk α) (vec_unit n j l hj hl β)
  have hre : c * (coef i k α * coef j l β) + (starRingEnd ℂ) c *
      (starRingEnd ℂ) (coef i k α * coef j l β) =
      ((2 * (c * (coef i k α * coef j l β)).re : ℝ) : ℂ) := by
    rw [← map_mul]
    apply Complex.ext <;> simp <;> ring
  rw [hre, Complex.coe_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hT)

end Span2


section Compress

/-- Compression onto `span{e_(a,b) : a, b < N}`. -/
def Cn (N : ℕ) : L2NN →L[ℂ] L2NN :=
  ∑ p ∈ Finset.range N ×ˢ Finset.range N, rankOne ℂ (e2 p.1 p.2) (e2 p.1 p.2)

lemma Cn_apply (N : ℕ) (x : L2NN) :
    Cn N x = ∑ p ∈ Finset.range N ×ˢ Finset.range N, lp.single 2 p (x p) := by
  unfold Cn
  rw [ContinuousLinearMap.coe_sum', Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro p _
  rw [rankOne_apply, inner_e2]
  unfold e2
  rw [← lp.single_smul, smul_eq_mul, mul_one]

lemma Cn_tendsto (x : L2NN) : Tendsto (fun N => Cn N x) atTop (𝓝 x) := by
  have hs := lp.hasSum_single (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x
  have hmono : Monotone (fun N : ℕ => Finset.range N ×ˢ Finset.range N) := by
    intro a b hab
    exact Finset.product_subset_product (Finset.range_mono hab) (Finset.range_mono hab)
  have hcov : ∀ p : ℕ × ℕ, ∃ N, p ∈ Finset.range N ×ˢ Finset.range N := by
    intro p
    refine ⟨max p.1 p.2 + 1, Finset.mem_product.2 ⟨?_, ?_⟩⟩ <;> simp <;> omega
  have ht := Filter.tendsto_atTop_finset_of_monotone hmono hcov
  have := hs.comp ht
  simp only [Cn_apply]
  exact this

lemma Cn_sa (N : ℕ) : adjoint (Cn N) = Cn N := by
  unfold Cn
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [adjoint_rankOne]

lemma rk_sandwich (x y : L2NN) (E : L2NN →L[ℂ] L2NN) :
    rankOne ℂ x x * E * rankOne ℂ y y = ⟪x, E y⟫_ℂ • rankOne ℂ x y := by
  ext z
  simp only [ContinuousLinearMap.mul_apply, rankOne_apply, map_smul, inner_smul_right,
    ContinuousLinearMap.smul_apply, smul_smul]
  ring_nf

lemma CEC_mem (N : ℕ) (E : L2NN →L[ℂ] L2NN) (hE : adjoint E = E) : Cn N * E * Cn N ∈ Vspan := by
  set S := Finset.range N ×ˢ Finset.range N with hS
  have hexp : Cn N * E * Cn N = ∑ p ∈ S, ∑ q ∈ S,
      ⟪e2 p.1 p.2, E (e2 q.1 q.2)⟫_ℂ • rankOne ℂ (e2 p.1 p.2) (e2 q.1 q.2) := by
    unfold Cn
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    exact rk_sandwich _ _ E
  have hsym : ∑ p ∈ S, ∑ q ∈ S, (starRingEnd ℂ) ⟪e2 p.1 p.2, E (e2 q.1 q.2)⟫_ℂ •
      rankOne ℂ (e2 q.1 q.2) (e2 p.1 p.2) =
      ∑ p ∈ S, ∑ q ∈ S, ⟪e2 p.1 p.2, E (e2 q.1 q.2)⟫_ℂ • rankOne ℂ (e2 p.1 p.2) (e2 q.1 q.2) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro p _
    congr 1
    rw [inner_conj_symm, ← adjoint_inner_right, hE]
  have h2 : Cn N * E * Cn N = (1 / 2 : ℝ) • ∑ p ∈ S, ∑ q ∈ S,
      (⟪e2 p.1 p.2, E (e2 q.1 q.2)⟫_ℂ • rankOne ℂ (e2 p.1 p.2) (e2 q.1 q.2) +
        (starRingEnd ℂ) ⟪e2 p.1 p.2, E (e2 q.1 q.2)⟫_ℂ • rankOne ℂ (e2 q.1 q.2) (e2 p.1 p.2)) := by
    simp only [Finset.sum_add_distrib]
    rw [hsym, ← hexp, ← two_smul ℝ (Cn N * E * Cn N), smul_smul]
    norm_num
  rw [h2]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro p hp
  apply Submodule.sum_mem
  intro q hq
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
  obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hq
  exact herm_mem N p.1 p.2 q.1 q.2 (Finset.mem_range.1 hp1) (Finset.mem_range.1 hp2)
    (Finset.mem_range.1 hq1) (Finset.mem_range.1 hq2) _

lemma rk_Cn (N : ℕ) (x y : L2NN) : Cn N * rankOne ℂ x y * Cn N = rankOne ℂ (Cn N x) (Cn N y) := by
  ext z
  simp only [ContinuousLinearMap.mul_apply, rankOne_apply, map_smul]
  rw [← adjoint_inner_left, Cn_sa]

lemma finrank_decomp (E : L2NN →L[ℂ] L2NN) (hfin : FiniteDimensional ℂ (LinearMap.range (E : L2NN →ₗ[ℂ] L2NN))) :
    ∃ (m : ℕ) (f g : Fin m → L2NN), E = ∑ r, rankOne ℂ (f r) (g r) := by
  set K := LinearMap.range (E : L2NN →ₗ[ℂ] L2NN)
  set b := stdOrthonormalBasis ℂ K
  refine ⟨Module.finrank ℂ K, fun r => (b r : L2NN), fun r => adjoint E (b r : L2NN), ?_⟩
  refine ContinuousLinearMap.ext (fun x => ?_)
  have hx : E x ∈ K := ⟨x, rfl⟩
  have h := b.sum_repr' (⟨E x, hx⟩ : K)
  have h2 := congrArg (fun y : K => (y : L2NN)) h
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
  rw [ContinuousLinearMap.coe_sum', Finset.sum_apply]
  conv_lhs => rw [← h2]
  apply Finset.sum_congr rfl
  intro r _
  rw [rankOne_apply, Submodule.coe_inner, adjoint_inner_left]

lemma approx (E : L2NN →L[ℂ] L2NN)
    (hfin : FiniteDimensional ℂ (LinearMap.range (E : L2NN →ₗ[ℂ] L2NN))) (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ‖E - Cn N * E * Cn N‖ < ε := by
  obtain ⟨m, f, g, hE⟩ := finrank_decomp E hfin
  have hC : ∀ N, Cn N * E * Cn N = ∑ r, rankOne ℂ (Cn N (f r)) (Cn N (g r)) := by
    intro N
    rw [hE, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    exact rk_Cn N _ _
  have hbound : ∀ N, ‖E - Cn N * E * Cn N‖ ≤
      ∑ r, (‖f r - Cn N (f r)‖ * ‖g r‖ + ‖Cn N (f r)‖ * ‖g r - Cn N (g r)‖) := by
    intro N
    rw [hC N]
    conv_lhs => rw [hE]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r _ => ?_))
    have e : rankOne ℂ (f r) (g r) - rankOne ℂ (Cn N (f r)) (Cn N (g r)) =
        rankOne ℂ (f r - Cn N (f r)) (g r) + rankOne ℂ (Cn N (f r)) (g r - Cn N (g r)) := by
      rw [map_sub, map_sub, ContinuousLinearMap.sub_apply]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_rankOne, norm_rankOne]
  have ht : Tendsto (fun N => ∑ r, (‖f r - Cn N (f r)‖ * ‖g r‖ + ‖Cn N (f r)‖ * ‖g r - Cn N (g r)‖))
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ r : Fin m, (0 * ‖g r‖ + ‖f r‖ * 0) := by simp
    rw [h0]
    apply tendsto_finset_sum
    intro r _
    have h1 : Tendsto (fun N => ‖f r - Cn N (f r)‖) atTop (𝓝 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.1 (Cn_tendsto (f r)))
      simpa [norm_sub_rev] using this
    have h2 : Tendsto (fun N => ‖g r - Cn N (g r)‖) atTop (𝓝 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.1 (Cn_tendsto (g r)))
      simpa [norm_sub_rev] using this
    have h3 : Tendsto (fun N => ‖Cn N (f r)‖) atTop (𝓝 ‖f r‖) := (Cn_tendsto (f r)).norm
    exact (h1.mul tendsto_const_nhds).add (h3.mul h2)
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨N, lt_of_le_of_lt (hbound N) hN⟩

lemma b1 : ∀ E : L2NN →L[ℂ] L2NN, 0 ≤ E → E ≤ 1 →
    FiniteDimensional ℂ (LinearMap.range (E : L2NN →ₗ[ℂ] L2NN)) →
    E ∈ closure (Submodule.span ℝ (effectsOf prodPOVMs) : Set (L2NN →L[ℂ] L2NN)) := by
  intro E h0 _ hfin
  have hE : adjoint E = E := isSelfAdjoint_iff'.1 ((nonneg_iff_isPositive E).1 h0).isSelfAdjoint
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := approx E hfin ε hε
  exact ⟨Cn N * E * Cn N, CEC_mem N E hE, by rw [dist_eq_norm]; exact hN⟩

end Compress

end RemA2B

open AgainstProb

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (M : Set (POVM H)) :
    ((∀ E : H →L[ℂ] H, 0 ≤ E → E ≤ 1 → FiniteDimensional ℂ (LinearMap.range (E : H →ₗ[ℂ] H)) →
        E ∈ closure (Submodule.span ℝ (effectsOf M) : Set (H →L[ℂ] H))) → ¬ Fragile M) ∧
      ((∀ E : L2NN →L[ℂ] L2NN, 0 ≤ E → E ≤ 1 →
          FiniteDimensional ℂ (LinearMap.range (E : L2NN →ₗ[ℂ] L2NN)) →
          E ∈ closure (Submodule.span ℝ (effectsOf prodPOVMs) : Set (L2NN →L[ℂ] L2NN))) ∧
        ¬ Fragile prodPOVMs) :=
  ⟨part_a M, RemA2B.b1, part_a prodPOVMs RemA2B.b1⟩

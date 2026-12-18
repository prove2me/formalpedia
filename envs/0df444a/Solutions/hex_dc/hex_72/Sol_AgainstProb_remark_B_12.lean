-- Prove2me | solution 1 for AgainstProb.remark_B_12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:28:46.139416+00:00
-- url     : https://prove2.me/submissions/6b35ee98-d29e-49f2-8da4-024c893e224e

import Mathlib
import Definitions.hex_14.hex_93.Def_AgainstProb_Bipartite

open QAlgorithms.Papers.Independent.Next46.P02 Filter Topology MeasureTheory
open scoped ENNReal InnerProductSpace symmDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace RemB12Aux

open AgainstProb ContinuousLinearMap InnerProductSpace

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

section TraceLemmas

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

end TraceLemmas

section Werner

lemma inner_e2 (i j k l : ℕ) :
    ⟪e2 i j, e2 k l⟫_ℂ = if (i, j) = (k, l) then 1 else 0 := by
  classical
  unfold e2
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : (i, j) = (k, l)
  · rw [if_pos h, h]; simp
  · rw [if_neg h, Pi.single_eq_of_ne h]; simp

/-- The index box `{0,…,n-1}²`. -/
def box (n : ℕ) : Finset (ℕ × ℕ) := Finset.range n ×ˢ Finset.range n

lemma sum_box_swap {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ × ℕ → M) :
    ∑ p ∈ box n, f (p.2, p.1) = ∑ p ∈ box n, f p := by
  simp only [box, Finset.sum_product]
  exact Finset.sum_comm

def vS (p : ℕ × ℕ) : L2NN := e2 p.1 p.2 + e2 p.2 p.1
def vA (p : ℕ × ℕ) : L2NN := e2 p.1 p.2 - e2 p.2 p.1

lemma inner_vS_vA (p q : ℕ × ℕ) : ⟪vS p, vA q⟫_ℂ = 0 := by
  obtain ⟨i, j⟩ := p
  obtain ⟨k, l⟩ := q
  simp only [vS, vA, inner_add_left, inner_sub_right, inner_e2]
  have e1 : ((j, i) = (k, l)) ↔ ((i, j) = (l, k)) := by
    simp only [Prod.mk.injEq]; tauto
  have e2 : ((j, i) = (l, k)) ↔ ((i, j) = (k, l)) := by
    simp only [Prod.mk.injEq]; tauto
  rw [if_congr e1 rfl rfl, if_congr e2 rfl rfl]
  ring

lemma inner_vA_vS (p q : ℕ × ℕ) : ⟪vA p, vS q⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_vS_vA]; simp

def cS (n : ℕ) : ℝ := 1 / (2 * n * (n + 1))
def cA (n : ℕ) : ℝ := 1 / (2 * n * (n - 1))

lemma cS_nonneg (n : ℕ) : 0 ≤ cS n := by unfold cS; positivity

lemma cA_nonneg (n : ℕ) (hn : 1 ≤ n) : 0 ≤ cA n := by
  unfold cA
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : 0 ≤ (n : ℝ) - 1 := by linarith
  positivity

/-- The symmetric Werner state on `ℂⁿ ⊗ ℂⁿ ⊆ ℓ²(ℕ × ℕ)`. -/
def rhoS (n : ℕ) : L2NN →L[ℂ] L2NN :=
  ∑ p ∈ box n, ((cS n : ℝ) : ℂ) • rankOne ℂ (vS p) (vS p)

/-- The antisymmetric Werner state on `ℂⁿ ⊗ ℂⁿ ⊆ ℓ²(ℕ × ℕ)`. -/
def rhoA (n : ℕ) : L2NN →L[ℂ] L2NN :=
  ∑ p ∈ box n, ((cA n : ℝ) : ℂ) • rankOne ℂ (vA p) (vA p)

lemma rhoS_isPos (n : ℕ) : (rhoS n).IsPositive := by
  unfold rhoS
  refine isPositive_sum _ (fun p _ => (isPos_rankOne_self _).smul_of_nonneg ?_)
  exact_mod_cast cS_nonneg n

lemma rhoA_isPos (n : ℕ) (hn : 1 ≤ n) : (rhoA n).IsPositive := by
  unfold rhoA
  refine isPositive_sum _ (fun p _ => (isPos_rankOne_self _).smul_of_nonneg ?_)
  exact_mod_cast cA_nonneg n hn

/-- `α(X) = Σ_{i,j<n} ⟨e_ij, X e_ij⟩`. -/
def alphaC (X : L2NN →L[ℂ] L2NN) (n : ℕ) : ℂ :=
  ∑ p ∈ box n, ⟪e2 p.1 p.2, X (e2 p.1 p.2)⟫_ℂ

/-- `β(X) = Σ_{i,j<n} ⟨e_ij, X e_ji⟩`. -/
def betaC (X : L2NN →L[ℂ] L2NN) (n : ℕ) : ℂ :=
  ∑ p ∈ box n, ⟪e2 p.1 p.2, X (e2 p.2 p.1)⟫_ℂ

lemma sum_inner_vS (X : L2NN →L[ℂ] L2NN) (n : ℕ) :
    ∑ p ∈ box n, ⟪vS p, X (vS p)⟫_ℂ = 2 * alphaC X n + 2 * betaC X n := by
  have e : ∀ p : ℕ × ℕ, ⟪vS p, X (vS p)⟫_ℂ =
      ⟪e2 p.1 p.2, X (e2 p.1 p.2)⟫_ℂ + ⟪e2 p.1 p.2, X (e2 p.2 p.1)⟫_ℂ +
      (⟪e2 p.2 p.1, X (e2 p.1 p.2)⟫_ℂ + ⟪e2 p.2 p.1, X (e2 p.2 p.1)⟫_ℂ) := by
    intro p
    simp only [vS, map_add, inner_add_left, inner_add_right]; ring
  simp only [e, Finset.sum_add_distrib]
  have h1 := sum_box_swap n (fun p => ⟪e2 p.1 p.2, X (e2 p.1 p.2)⟫_ℂ)
  have h2 := sum_box_swap n (fun p => ⟪e2 p.1 p.2, X (e2 p.2 p.1)⟫_ℂ)
  simp only at h1 h2
  rw [h1, h2, alphaC, betaC]
  ring

lemma sum_inner_vA (X : L2NN →L[ℂ] L2NN) (n : ℕ) :
    ∑ p ∈ box n, ⟪vA p, X (vA p)⟫_ℂ = 2 * alphaC X n - 2 * betaC X n := by
  have e : ∀ p : ℕ × ℕ, ⟪vA p, X (vA p)⟫_ℂ =
      ⟪e2 p.1 p.2, X (e2 p.1 p.2)⟫_ℂ - ⟪e2 p.1 p.2, X (e2 p.2 p.1)⟫_ℂ -
      (⟪e2 p.2 p.1, X (e2 p.1 p.2)⟫_ℂ - ⟪e2 p.2 p.1, X (e2 p.2 p.1)⟫_ℂ) := by
    intro p
    simp only [vA, map_sub, inner_sub_left, inner_sub_right]; ring
  simp only [e, Finset.sum_sub_distrib]
  have h1 := sum_box_swap n (fun p => ⟪e2 p.1 p.2, X (e2 p.1 p.2)⟫_ℂ)
  have h2 := sum_box_swap n (fun p => ⟪e2 p.1 p.2, X (e2 p.2 p.1)⟫_ℂ)
  simp only at h1 h2
  rw [h1, h2, alphaC, betaC]
  ring

lemma hasSum_rhoS (X : L2NN →L[ℂ] L2NN) (n : ℕ) :
    HasSum (fun i => basisDiagonal referenceBasis (X * rhoS n) i)
      ((cS n : ℂ) * (2 * alphaC X n + 2 * betaC X n)) := by
  have h := hasSum_mul_finrank X (box n) (fun _ => ((cS n : ℝ) : ℂ)) vS vS
  rw [← Finset.mul_sum, sum_inner_vS] at h
  exact h

lemma hasSum_rhoA (X : L2NN →L[ℂ] L2NN) (n : ℕ) :
    HasSum (fun i => basisDiagonal referenceBasis (X * rhoA n) i)
      ((cA n : ℂ) * (2 * alphaC X n - 2 * betaC X n)) := by
  have h := hasSum_mul_finrank X (box n) (fun _ => ((cA n : ℝ) : ℂ)) vA vA
  rw [← Finset.mul_sum, sum_inner_vA] at h
  exact h

lemma alphaC_one (n : ℕ) : alphaC 1 n = (n : ℂ) ^ 2 := by
  have e : ∀ p : ℕ × ℕ, ⟪e2 p.1 p.2, (1 : L2NN →L[ℂ] L2NN) (e2 p.1 p.2)⟫_ℂ = 1 := by
    intro p; rw [ContinuousLinearMap.one_apply, inner_e2, if_pos rfl]
  simp only [alphaC, e, Finset.sum_const, box, Finset.card_product, Finset.card_range,
    nsmul_eq_mul, mul_one]
  push_cast; ring

lemma betaC_one (n : ℕ) : betaC 1 n = n := by
  have e : ∀ p : ℕ × ℕ, ⟪e2 p.1 p.2, (1 : L2NN →L[ℂ] L2NN) (e2 p.2 p.1)⟫_ℂ =
      if p.1 = p.2 then 1 else 0 := by
    intro p; rw [ContinuousLinearMap.one_apply, inner_e2]
    by_cases h : p.1 = p.2
    · rw [if_pos (by rw [h]), if_pos h]
    · rw [if_neg (by intro h'; exact h (Prod.mk.inj h').1), if_neg h]
  simp only [betaC, e, box, Finset.sum_product]
  simp
  rw [Finset.filter_true_of_mem (fun x hx => Finset.mem_range.1 hx), Finset.card_range]

lemma hasSum_rhoS_one (n : ℕ) (hn : 1 ≤ n) :
    HasSum (fun i => basisDiagonal referenceBasis (rhoS n) i) 1 := by
  have h := hasSum_rhoS 1 n
  rw [one_mul, alphaC_one, betaC_one] at h
  convert h using 1
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (n : ℂ) ≠ 0 := by
    intro h0
    have : (n : ℝ) = 0 := by exact_mod_cast h0
    linarith
  have h3 : (n : ℂ) + 1 ≠ 0 := by
    intro h0
    have : (n : ℝ) + 1 = 0 := by exact_mod_cast h0
    linarith
  simp only [cS]
  push_cast
  field_simp

lemma hasSum_rhoA_one (n : ℕ) (hn : 2 ≤ n) :
    HasSum (fun i => basisDiagonal referenceBasis (rhoA n) i) 1 := by
  have h := hasSum_rhoA 1 n
  rw [one_mul, alphaC_one, betaC_one] at h
  convert h using 1
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : ((n : ℂ) - 1) ≠ 0 := by
    intro h0
    have : ((n : ℝ) - 1 : ℝ) = 0 := by exact_mod_cast h0
    linarith
  have h2 : (n : ℂ) ≠ 0 := by
    intro h0
    have : (n : ℝ) = 0 := by exact_mod_cast h0
    linarith
  simp only [cA]
  push_cast
  field_simp

lemma rhoS_mul_rhoA (m n : ℕ) : rhoS m * rhoA n = 0 := by
  simp only [rhoS, rhoA, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, mul_def,
    rankOne_comp_rankOne, inner_vS_vA, zero_smul, smul_zero, Finset.sum_const_zero]

lemma rhoA_mul_rhoS (m n : ℕ) : rhoA n * rhoS m = 0 := by
  simp only [rhoS, rhoA, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, mul_def,
    rankOne_comp_rankOne, inner_vA_vS, zero_smul, smul_zero, Finset.sum_const_zero]

lemma rhoS_density (n : ℕ) (hn : 1 ≤ n) : HayashiHoeffding.IsDensityOp (rhoS n) :=
  isDensityOp_of_hasSum _ (rhoS_isPos n) (hasSum_rhoS_one n hn)

lemma rhoA_density (n : ℕ) (hn : 2 ≤ n) : HayashiHoeffding.IsDensityOp (rhoA n) :=
  isDensityOp_of_hasSum _ (rhoA_isPos n (by omega)) (hasSum_rhoA_one n hn)

lemma traceNorm_rhoA_sub_rhoS (m n : ℕ) (hm : 1 ≤ m) (hn : 2 ≤ n) :
    modulusTraceNorm (rhoA n - rhoS m) = 2 :=
  traceNorm_sub_of_orth _ _ (rhoA_isPos n (by omega)) (rhoS_isPos m) (rhoA_mul_rhoS m n)
    (rhoS_mul_rhoA m n) (hasSum_rhoA_one n hn) (hasSum_rhoS_one m hm)

end Werner

section Ineq

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma re_inner_swap_of_isPos (X : H →L[ℂ] H) (hX : X.IsPositive) (x y : H) :
    RCLike.re ⟪y, X x⟫_ℂ = RCLike.re ⟪x, X y⟫_ℂ := by
  have hXa : adjoint X = X := isSelfAdjoint_iff'.1 hX.isSelfAdjoint
  have h1 : ⟪y, X x⟫_ℂ = ⟪X y, x⟫_ℂ := by
    rw [← adjoint_inner_left, hXa]
  rw [h1]; exact inner_re_symm _ _

lemma abs_re_inner_le (X : H →L[ℂ] H) (hX : X.IsPositive) (x y : H) :
    |RCLike.re ⟪x, X y⟫_ℂ| ≤ (RCLike.re ⟪x, X x⟫_ℂ + RCLike.re ⟪y, X y⟫_ℂ) / 2 := by
  have h1 := hX.re_inner_nonneg_right (x + y)
  have h2 := hX.re_inner_nonneg_right (x - y)
  have hs := re_inner_swap_of_isPos X hX x y
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right] at h1 h2
  rw [abs_le]
  constructor <;> linarith

end Ineq

section TensorPos

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma inner_sum_smul_sum (B : H →L[ℂ] H) (s : Finset ℕ) (c : ℕ → ℂ) (e : ℕ → H) :
    ⟪∑ j ∈ s, c j • e j, B (∑ i ∈ s, c i • e i)⟫_ℂ =
      ∑ j ∈ s, ∑ i ∈ s, (starRingEnd ℂ) (c j) * c i * ⟪e j, B (e i)⟫_ℂ := by
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_smul_left, map_sum, inner_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, inner_smul_right]
  ring

lemma re_sum_tensor_nonneg (A B : H →L[ℂ] H) (hA : A.IsPositive) (hB : B.IsPositive)
    (e1 : ℕ → H) (n : ℕ) :
    0 ≤ RCLike.re (∑ p ∈ box n, ⟪e1 p.1, A (e1 p.2)⟫_ℂ * ⟪e1 p.2, B (e1 p.1)⟫_ℂ) := by
  set D := CFC.sqrt A with hDdef
  have hD : 0 ≤ D := CFC.sqrt_nonneg A
  have hDD : D * D = A := CFC.sqrt_mul_sqrt_self A ((nonneg_iff_isPositive A).2 hA)
  have hDsa : adjoint D = D :=
    isSelfAdjoint_iff'.1 ((nonneg_iff_isPositive D).1 hD).isSelfAdjoint
  have hA' : ∀ x y : H, ⟪x, A y⟫_ℂ = ⟪D x, D y⟫_ℂ := by
    intro x y
    rw [← hDD, ContinuousLinearMap.mul_apply, ← adjoint_inner_left, hDsa]
  set b := (referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) with hb
  have hterm : ∀ p : ℕ × ℕ, HasSum (fun k => ⟪D (e1 p.1), b k⟫_ℂ * ⟪b k, D (e1 p.2)⟫_ℂ *
      ⟪e1 p.2, B (e1 p.1)⟫_ℂ) (⟪e1 p.1, A (e1 p.2)⟫_ℂ * ⟪e1 p.2, B (e1 p.1)⟫_ℂ) := by
    intro p
    rw [hA']
    exact (b.hasSum_inner_mul_inner (D (e1 p.1)) (D (e1 p.2))).mul_right _
  have hsum := hasSum_sum (s := box n) (fun p _ => hterm p)
  set y : basisIndex ℂ H → H := fun k => ∑ i ∈ Finset.range n, ⟪D (e1 i), b k⟫_ℂ • e1 i
    with hy
  have hk : ∀ k, ∑ p ∈ box n, ⟪D (e1 p.1), b k⟫_ℂ * ⟪b k, D (e1 p.2)⟫_ℂ *
      ⟪e1 p.2, B (e1 p.1)⟫_ℂ = ⟪y k, B (y k)⟫_ℂ := by
    intro k
    simp only [hy]
    rw [inner_sum_smul_sum, box, Finset.sum_product]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [← inner_conj_symm (b k) (D (e1 j))]
    ring
  have hre := hsum.mapL Complex.reCLM
  refine hre.nonneg (fun k => ?_)
  simp only [Complex.reCLM_apply]
  rw [hk k]
  exact hB.re_inner_nonneg_right (y k)

end TensorPos

section Rects

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Measurable rectangles. -/
def rects (α β : Type*) [MeasurableSpace α] [MeasurableSpace β] : Set (Set (α × β)) :=
  Set.image2 (· ×ˢ ·) {s : Set α | MeasurableSet s} {t : Set β | MeasurableSet t}

lemma isSetSemiring_rects : IsSetSemiring (rects α β) := by
  classical
  refine ⟨⟨∅, MeasurableSet.empty, ∅, MeasurableSet.empty, Set.empty_prod⟩, ?_, ?_⟩
  · rintro _ ⟨s, hs, t, ht, rfl⟩ _ ⟨s', hs', t', ht', rfl⟩
    exact ⟨s ∩ s', hs.inter hs', t ∩ t', ht.inter ht', (Set.prod_inter_prod).symm⟩
  · rintro _ ⟨s, hs, t, ht, rfl⟩ _ ⟨s', hs', t', ht', rfl⟩
    refine ⟨{(s \ s') ×ˢ t, (s ∩ s') ×ˢ (t \ t')}, ?_, ?_, ?_⟩
    · intro u hu
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl
      · exact ⟨s \ s', hs.diff hs', t, ht, rfl⟩
      · exact ⟨s ∩ s', hs.inter hs', t \ t', ht.diff ht', rfl⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton]
      refine Set.PairwiseDisjoint.insert (Set.pairwiseDisjoint_singleton _ _) ?_
      intro j hj _
      simp only [Set.mem_singleton_iff] at hj
      subst hj
      show Disjoint ((s \ s') ×ˢ t) ((s ∩ s') ×ˢ (t \ t'))
      rw [Set.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Set.mem_prod, Set.mem_diff, Set.mem_inter_iff] at h1 h2
      exact h1.1.2 h2.1.2
    · ext ⟨a, b⟩
      simp only [Set.mem_diff, Set.mem_prod, Finset.coe_insert, Finset.coe_singleton,
        Set.sUnion_insert, Set.sUnion_singleton, Set.mem_union, Set.mem_inter_iff]
      tauto

lemma generateFrom_rects :
    (inferInstance : MeasurableSpace (α × β)) = MeasurableSpace.generateFrom (rects α β) :=
  generateFrom_prod.symm

lemma measurableSet_of_mem_rects {u : Set (α × β)} (hu : u ∈ rects α β) : MeasurableSet u := by
  obtain ⟨s, hs, t, ht, rfl⟩ := hu
  exact hs.prod ht

end Rects

section ProdPOVM

lemma alphaC_add (X Y : L2NN →L[ℂ] L2NN) (n : ℕ) :
    alphaC (X + Y) n = alphaC X n + alphaC Y n := by
  simp only [alphaC, ContinuousLinearMap.add_apply, inner_add_right, Finset.sum_add_distrib]

lemma betaC_add (X Y : L2NN →L[ℂ] L2NN) (n : ℕ) :
    betaC (X + Y) n = betaC X n + betaC Y n := by
  simp only [betaC, ContinuousLinearMap.add_apply, inner_add_right, Finset.sum_add_distrib]

lemma betaC_sum {ι : Type*} (s : Finset ι) (X : ι → L2NN →L[ℂ] L2NN) (n : ℕ) :
    betaC (∑ i ∈ s, X i) n = ∑ i ∈ s, betaC (X i) n := by
  simp only [betaC, ContinuousLinearMap.coe_sum', Finset.sum_apply, inner_sum]
  exact Finset.sum_comm

/-- `α_F = Re α(N(F))`. -/
def aR (N : POVM L2NN) (n : ℕ) (F : Set N.Ω) : ℝ := RCLike.re (alphaC (N.eff F) n)
/-- `β_F = Re β(N(F))`. -/
def bR (N : POVM L2NN) (n : ℕ) (F : Set N.Ω) : ℝ := RCLike.re (betaC (N.eff F) n)

lemma aR_nonneg (N : POVM L2NN) (n : ℕ) (F : Set N.Ω) : 0 ≤ aR N n F := by
  unfold aR alphaC
  rw [map_sum]
  exact Finset.sum_nonneg (fun p _ => re_inner_eff_nonneg N F _)

lemma abs_bR_le (N : POVM L2NN) (n : ℕ) (F : Set N.Ω) : |bR N n F| ≤ aR N n F := by
  unfold aR bR alphaC betaC
  rw [map_sum, map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h := Finset.sum_le_sum (s := box n) (fun p _ => abs_re_inner_le (N.eff F) (eff_isPos N F)
    (e2 p.1 p.2) (e2 p.2 p.1))
  refine h.trans (le_of_eq ?_)
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  have h2 := sum_box_swap n (fun p => RCLike.re ⟪e2 p.1 p.2, N.eff F (e2 p.1 p.2)⟫_ℂ)
  simp only at h2
  rw [h2]
  ring

lemma aR_union (N : POVM L2NN) (n : ℕ) {F G : Set N.Ω} (hF : MeasurableSet F)
    (hG : MeasurableSet G) (hd : Disjoint F G) : aR N n (F ∪ G) = aR N n F + aR N n G := by
  unfold aR
  rw [eff_union N hF hG hd, alphaC_add, map_add]

lemma bR_union (N : POVM L2NN) (n : ℕ) {F G : Set N.Ω} (hF : MeasurableSet F)
    (hG : MeasurableSet G) (hd : Disjoint F G) : bR N n (F ∪ G) = bR N n F + bR N n G := by
  unfold bR
  rw [eff_union N hF hG hd, betaC_add, map_add]

lemma aR_univ (N : POVM L2NN) (n : ℕ) : aR N n Set.univ = (n : ℝ) ^ 2 := by
  unfold aR
  rw [N.eff_univ, alphaC_one]
  norm_cast

lemma bR_univ (N : POVM L2NN) (n : ℕ) : bR N n Set.univ = n := by
  unfold bR
  rw [N.eff_univ, betaC_one]
  simp

lemma bR_rect_nonneg (N : POVM L2NN) (MA MB : POVM L2N) (φ : N.Ω ≃ᵐ MA.Ω × MB.Ω)
    (hT : ∀ FA : Set MA.Ω, ∀ FB : Set MB.Ω, MeasurableSet FA → MeasurableSet FB →
      IsTensorOf (N.eff (φ ⁻¹' (FA ×ˢ FB))) (MA.eff FA) (MB.eff FB))
    (n : ℕ) {FA : Set MA.Ω} {FB : Set MB.Ω} (hA : MeasurableSet FA) (hB : MeasurableSet FB) :
    0 ≤ bR N n (φ ⁻¹' (FA ×ˢ FB)) := by
  unfold bR betaC
  have e : ∀ p : ℕ × ℕ, ⟪e2 p.1 p.2, N.eff (φ ⁻¹' (FA ×ˢ FB)) (e2 p.2 p.1)⟫_ℂ =
      ⟪e1 p.1, MA.eff FA (e1 p.2)⟫_ℂ * ⟪e1 p.2, MB.eff FB (e1 p.1)⟫_ℂ :=
    fun p => hT FA FB hA hB p.1 p.2 p.2 p.1
  simp only [e]
  exact re_sum_tensor_nonneg (MA.eff FA) (MB.eff FB) (eff_isPos MA FA) (eff_isPos MB FB) e1 n

end ProdPOVM

section Approx

lemma bR_nonneg (N : POVM L2NN) (MA MB : POVM L2N) (φ : N.Ω ≃ᵐ MA.Ω × MB.Ω)
    (hT : ∀ FA : Set MA.Ω, ∀ FB : Set MB.Ω, MeasurableSet FA → MeasurableSet FB →
      IsTensorOf (N.eff (φ ⁻¹' (FA ×ˢ FB))) (MA.eff FA) (MB.eff FB))
    (n : ℕ) {F : Set N.Ω} (hF : MeasurableSet F) : 0 ≤ bR N n F := by
  classical
  choose μ hμ using fun p : ℕ × ℕ => N.sigma_additive (e2 p.1 p.2)
  set lam : Measure N.Ω := ∑ p ∈ box n, μ p with hlamdef
  have hlam : ∀ E, MeasurableSet E → lam E = ENNReal.ofReal (aR N n E) := by
    intro E hE
    rw [hlamdef, Measure.coe_finset_sum, Finset.sum_apply]
    simp only [hμ _ E hE]
    rw [aR, alphaC, map_sum, ENNReal.ofReal_sum_of_nonneg
      (fun p _ => re_inner_eff_nonneg N E _)]
  haveI : IsFiniteMeasure lam :=
    ⟨by rw [hlam _ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
  by_contra hneg
  push_neg at hneg
  set δ := - bR N n F with hδ
  have hδpos : 0 < δ := by linarith
  have h'C : ∃ D : Set (Set (MA.Ω × MB.Ω)), D.Countable ∧ D ⊆ rects MA.Ω MB.Ω ∧
      (lam.map φ) (⋃₀ D)ᶜ = 0 := by
    refine ⟨{Set.univ}, Set.countable_singleton _, ?_, by simp⟩
    rw [Set.singleton_subset_iff]
    exact ⟨Set.univ, MeasurableSet.univ, Set.univ, MeasurableSet.univ, Set.univ_prod_univ⟩
  obtain ⟨t, ht, hlt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring
    (μ := lam.map φ) isSetSemiring_rects h'C generateFrom_rects (φ.symm.measurable hF)
    (ENNReal.ofReal_pos.2 hδpos)
  rw [MeasurableEquiv.map_apply] at hlt
  have hpre : φ ⁻¹' (t ∆ (φ.symm ⁻¹' F)) = (φ ⁻¹' t) ∆ F := by
    ext x; simp [Set.mem_symmDiff]
  rw [hpre] at hlt
  obtain ⟨P, hP⟩ := (isSetSemiring_rects).mem_supClosure_iff.1 ht
  set G := φ ⁻¹' t with hGdef
  have ht_eq : t = ⋃ q ∈ P.parts, q := by
    conv_lhs => rw [← P.sup_parts]
    rw [Finset.sup_id_set_eq_sUnion, Set.sUnion_eq_biUnion]
    rfl
  have hG_eq : G = ⋃ q ∈ P.parts, φ ⁻¹' q := by
    have h1 : G = φ ⁻¹' (⋃ q ∈ P.parts, q) := by
      rw [hGdef]; exact congrArg (fun u => φ ⁻¹' u) ht_eq
    rw [h1, Set.preimage_iUnion₂]
  have hmeas : ∀ q ∈ P.parts, MeasurableSet (φ ⁻¹' q) :=
    fun q hq => φ.measurable (measurableSet_of_mem_rects (hP hq))
  have hdisj : (↑P.parts : Set (Set (MA.Ω × MB.Ω))).PairwiseDisjoint (fun q => φ ⁻¹' q) :=
    fun a ha b hb hab => (P.disjoint ha hb hab).preimage φ
  have hGm : MeasurableSet G := by
    rw [hG_eq]; exact Finset.measurableSet_biUnion _ hmeas
  have hbG : 0 ≤ bR N n G := by
    have : bR N n G = ∑ q ∈ P.parts, bR N n (φ ⁻¹' q) := by
      unfold bR
      rw [hG_eq, eff_finset_union N P.parts (fun q => φ ⁻¹' q) hmeas hdisj, betaC_sum, map_sum]
    rw [this]
    refine Finset.sum_nonneg (fun q hq => ?_)
    obtain ⟨FA, hFA, FB, hFB, rfl⟩ := hP hq
    exact bR_rect_nonneg N MA MB φ hT n hFA hFB
  have hsF : bR N n F = bR N n (F ∩ G) + bR N n (F \ G) := by
    rw [← bR_union N n (hF.inter hGm) (hF.diff hGm) Set.disjoint_sdiff_inter.symm,
      Set.inter_union_diff]
  have hsG : bR N n G = bR N n (F ∩ G) + bR N n (G \ F) := by
    rw [Set.inter_comm, ← bR_union N n (hGm.inter hF) (hGm.diff hF)
      Set.disjoint_sdiff_inter.symm, Set.inter_union_diff]
  have hsym : lam ((G) ∆ F) = lam (G \ F) + lam (F \ G) := by
    rw [Set.symmDiff_def, measure_union disjoint_sdiff_sdiff (hF.diff hGm)]
  rw [hsym, hlam _ (hGm.diff hF), hlam _ (hF.diff hGm),
    ← ENNReal.ofReal_add (aR_nonneg N n _) (aR_nonneg N n _),
    ENNReal.ofReal_lt_ofReal_iff hδpos] at hlt
  have h1 := abs_le.1 (abs_bR_le N n (G \ F))
  have h2 := abs_le.1 (abs_bR_le N n (F \ G))
  linarith [h1.1, h1.2, h2.1, h2.2]

end Approx

section Final

lemma alphaC_sum {ι : Type*} (s : Finset ι) (X : ι → L2NN →L[ℂ] L2NN) (n : ℕ) :
    alphaC (∑ i ∈ s, X i) n = ∑ i ∈ s, alphaC (X i) n := by
  simp only [alphaC, ContinuousLinearMap.coe_sum', Finset.sum_apply, inner_sum]
  exact Finset.sum_comm

lemma tr_diff (X : L2NN →L[ℂ] L2NN) (n : ℕ) :
    tr (X * (rhoA n - rhoS n)) = 2 * (cA n - cS n) * RCLike.re (alphaC X n) -
      2 * (cA n + cS n) * RCLike.re (betaC X n) := by
  have h := (hasSum_rhoA X n).sub (hasSum_rhoS X n)
  have h' : HasSum (fun i => basisDiagonal referenceBasis (X * (rhoA n - rhoS n)) i)
      ((cA n : ℂ) * (2 * alphaC X n - 2 * betaC X n) -
        (cS n : ℂ) * (2 * alphaC X n + 2 * betaC X n)) := by
    refine h.congr_fun (fun i => ?_)
    simp only [basisDiagonal, mul_sub, ContinuousLinearMap.sub_apply, inner_sub_right]
  unfold tr basisOperatorTrace
  rw [h'.tsum_eq]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.sub_im, Complex.mul_im, RCLike.re_to_complex]
  norm_num
  ring

lemma cS_le_cA (n : ℕ) (hn : 2 ≤ n) : cS n ≤ cA n := by
  unfold cS cA
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  apply one_div_le_one_div_of_le
  · have : 0 < (n : ℝ) - 1 := by linarith
    positivity
  · nlinarith

lemma Kbound (n : ℕ) (hn : 2 ≤ n) :
    2 * (cA n - cS n) * (n : ℝ) ^ 2 + 2 * (cA n + cS n) * n ≤ 8 / n := by
  unfold cS cA
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : 0 < (n : ℝ) - 1 := by linarith
    exact this.ne'
  have hn2 : (n : ℝ) + 1 ≠ 0 := by positivity
  have e : 2 * (1 / (2 * (n : ℝ) * (n - 1)) - 1 / (2 * n * (n + 1))) * (n : ℝ) ^ 2 +
      2 * (1 / (2 * (n : ℝ) * (n - 1)) + 1 / (2 * n * (n + 1))) * n =
      4 * n / ((n - 1) * (n + 1)) := by
    field_simp
    ring
  rw [e, div_le_div_iff₀ (by have : 0 < (n : ℝ) - 1 := by linarith
                             positivity) (by positivity)]
  nlinarith

lemma tv_bound (N : POVM L2NN) (n : ℕ) (hb : ∀ F : Set N.Ω, MeasurableSet F → 0 ≤ bR N n F)
    (hn : 2 ≤ n) :
    tvNorm (probRep N.toOpMeasure (rhoA n - rhoS n)) ≤ ENNReal.ofReal (8 / n) := by
  unfold tvNorm
  refine iSup_le (fun m => iSup_le (fun F => iSup_le (fun hF => ?_)))
  obtain ⟨hFm, hFd⟩ := hF
  set c1 := 2 * (cA n - cS n) with hc1
  set c2 := 2 * (cA n + cS n) with hc2
  have hc1n : 0 ≤ c1 := by have := cS_le_cA n hn; rw [hc1]; linarith
  have hc2n : 0 ≤ c2 := by
    have := cS_nonneg n; have := cA_nonneg n (by omega); rw [hc2]; linarith
  have hterm : ∀ i, |probRep N.toOpMeasure (rhoA n - rhoS n) (F i)| ≤
      c1 * aR N n (F i) + c2 * bR N n (F i) := by
    intro i
    have e : probRep N.toOpMeasure (rhoA n - rhoS n) (F i) =
        c1 * aR N n (F i) - c2 * bR N n (F i) := by
      unfold probRep aR bR
      rw [tr_diff]
    rw [e]
    have ha := aR_nonneg N n (F i)
    have hb := hb _ (hFm i)
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hc1n ha, mul_nonneg hc2n hb]
  set U := ⋃ i ∈ (Finset.univ : Finset (Fin m)), F i with hU
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion _ (fun i _ => hFm i)
  have hdisj : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint F :=
    fun i _ j _ hij => hFd hij
  have hsumA : ∑ i, aR N n (F i) = aR N n U := by
    unfold aR
    rw [hU, eff_finset_union N Finset.univ F (fun i _ => hFm i) hdisj, alphaC_sum, map_sum]
  have hsumB : ∑ i, bR N n (F i) = bR N n U := by
    unfold bR
    rw [hU, eff_finset_union N Finset.univ F (fun i _ => hFm i) hdisj, betaC_sum, map_sum]
  have hA : aR N n U ≤ (n : ℝ) ^ 2 := by
    have := aR_union N n hUm hUm.compl disjoint_compl_right
    rw [Set.union_compl_self, aR_univ] at this
    linarith [aR_nonneg N n Uᶜ]
  have hB : bR N n U ≤ n := by
    have := bR_union N n hUm hUm.compl disjoint_compl_right
    rw [Set.union_compl_self, bR_univ] at this
    linarith [hb _ hUm.compl]
  calc ∑ i, ENNReal.ofReal |probRep N.toOpMeasure (rhoA n - rhoS n) (F i)|
      ≤ ∑ i, ENNReal.ofReal (c1 * aR N n (F i) + c2 * bR N n (F i)) :=
        Finset.sum_le_sum (fun i _ => ENNReal.ofReal_le_ofReal (hterm i))
    _ = ENNReal.ofReal (∑ i, (c1 * aR N n (F i) + c2 * bR N n (F i))) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro i _
        exact add_nonneg (mul_nonneg hc1n (aR_nonneg N n _))
          (mul_nonneg hc2n (hb _ (hFm i)))
    _ ≤ ENNReal.ofReal (8 / n) := by
        apply ENNReal.ofReal_le_ofReal
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsumA, hsumB]
        refine le_trans ?_ (Kbound n hn)
        rw [← hc1, ← hc2]
        nlinarith [mul_le_mul_of_nonneg_left hA hc1n, mul_le_mul_of_nonneg_left hB hc2n]

end Final

section Sep

lemma betaC_eq_fin (X : L2NN →L[ℂ] L2NN) (n : ℕ) :
    betaC X n = ∑ r : Fin (n * n),
      ⟪e2 (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2,
        X (e2 (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm r).1)⟫_ℂ := by
  rw [betaC, box, Finset.sum_product]
  rw [Finset.sum_range]
  simp_rw [Finset.sum_range (fun j => ⟪e2 _ j, X (e2 j _)⟫_ℂ)]
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp finProdFinEquiv.symm
    (fun q : Fin n × Fin n => ⟪e2 q.1 q.2, X (e2 q.2 q.1)⟫_ℂ)).symm

lemma re_betaC_tensor_nonneg (T : L2NN →L[ℂ] L2NN) (P Q : L2N →L[ℂ] L2N) (hP : 0 ≤ P)
    (hQ : 0 ≤ Q) (hT : IsTensorOf T P Q) (n : ℕ) : 0 ≤ RCLike.re (betaC T n) := by
  unfold betaC
  have e : ∀ p : ℕ × ℕ, ⟪e2 p.1 p.2, T (e2 p.2 p.1)⟫_ℂ =
      ⟪e1 p.1, P (e1 p.2)⟫_ℂ * ⟪e1 p.2, Q (e1 p.1)⟫_ℂ := fun p => hT p.1 p.2 p.2 p.1
  simp only [e]
  exact re_sum_tensor_nonneg P Q ((nonneg_iff_isPositive P).1 hP)
    ((nonneg_iff_isPositive Q).1 hQ) e1 n

lemma bR_nonneg_sep (N : POVM L2NN) (hN : N ∈ sepPOVMs) (n : ℕ) {F : Set N.Ω}
    (hF : MeasurableSet F) : 0 ≤ bR N n F := by
  by_contra hneg
  push_neg at hneg
  set δ := - bR N n F with hδ
  have hδpos : 0 < δ := by linarith
  set k := n * n
  have hε : 0 < δ / (k + 1) := by positivity
  obtain ⟨m, P, Q, T, hPQT, happrox⟩ := hN F hF k
    (fun r => e2 (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2)
    (fun r => e2 (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm r).1) (δ / (k + 1)) hε
  have hsplit : bR N n F = RCLike.re (betaC (∑ i, T i) n) +
      RCLike.re (∑ r : Fin k, ⟪e2 (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2,
        (N.eff F - ∑ i, T i) (e2 (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm r).1)⟫_ℂ) := by
    unfold bR
    rw [← map_add, betaC_eq_fin, betaC_eq_fin, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    rw [ContinuousLinearMap.sub_apply, inner_sub_right]
    ring
  have hT : 0 ≤ RCLike.re (betaC (∑ i, T i) n) := by
    rw [betaC_sum, map_sum]
    exact Finset.sum_nonneg (fun i _ =>
      re_betaC_tensor_nonneg (T i) (P i) (Q i) (hPQT i).1 (hPQT i).2.1 (hPQT i).2.2 n)
  have herr : |RCLike.re (∑ r : Fin k, ⟪e2 (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2,
        (N.eff F - ∑ i, T i) (e2 (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm r).1)⟫_ℂ)|
      ≤ k * (δ / (k + 1)) := by
    refine (RCLike.abs_re_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
      (fun r _ => (happrox r).le)
    simpa using this
  have hk : (k : ℝ) * (δ / (k + 1)) < δ := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have := (abs_le.1 herr).1
  linarith

end Sep

end RemB12Aux

open AgainstProb RemB12Aux

theorem solution :
    ¬ Robust sepPOVMs ∧ ∀ M' : Set (POVM L2NN), M' ⊆ sepPOVMs → ¬ Robust M' := by
  have key : ∀ M' : Set (POVM L2NN), M' ⊆ sepPOVMs → ¬ Robust M' := by
    intro M' hM' hR
    let ρ : ℕ → DensityOp L2NN := fun k => ⟨rhoA (k + 2), rhoA_density (k + 2) (by omega)⟩
    let σ : ℕ → DensityOp L2NN := fun k => ⟨rhoS (k + 2), rhoS_density (k + 2) (by omega)⟩
    let S : Set (DensityOp L2NN) := Set.range σ
    have hup : ∀ k, distSet (dM M') (ρ k) S ≤
        (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (8 / ((k + 2 : ℕ) : ℝ)) := by
      intro k
      refine le_trans (iInf₂_le (σ k) ⟨k, rfl⟩) ?_
      unfold dM
      gcongr
      unfold normM
      exact iSup₂_le (fun N hN => tv_bound N (k + 2)
        (fun F hF => bR_nonneg_sep N (hM' hN) (k + 2) hF) (by omega))
    have hlim : Tendsto (fun k : ℕ => (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (8 / ((k + 2 : ℕ) : ℝ)))
        atTop (𝓝 0) := by
      have h8 : Tendsto (fun k : ℕ => 8 / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat 8).comp (tendsto_add_atTop_nat 2)
      have h := ENNReal.Tendsto.const_mul (a := (1 / 2 : ℝ≥0∞)) (ENNReal.tendsto_ofReal h8)
        (Or.inr (by simp))
      simpa using h
    have h1 : Tendsto (fun k => distSet (dM M') (ρ k) S) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun k => bot_le) hup
    have h2 := hR S ρ h1
    have h3 : ∀ k, distSet traceDist (ρ k) S = 1 := by
      intro k
      apply le_antisymm
      · refine le_trans (iInf₂_le (σ 0) ⟨0, rfl⟩) (le_of_eq ?_)
        unfold traceDist
        show ENNReal.ofReal (modulusTraceNorm (rhoA (k + 2) - rhoS (0 + 2)) / 2) = 1
        rw [traceNorm_rhoA_sub_rhoS (0 + 2) (k + 2) (by omega) (by omega)]
        norm_num
      · refine le_iInf₂ (fun τ hτ => ?_)
        obtain ⟨m, rfl⟩ := hτ
        unfold traceDist
        show 1 ≤ ENNReal.ofReal (modulusTraceNorm (rhoA (k + 2) - rhoS (m + 2)) / 2)
        rw [traceNorm_rhoA_sub_rhoS (m + 2) (k + 2) (by omega) (by omega)]
        norm_num
    simp only [h3] at h2
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)
  exact ⟨key sepPOVMs subset_rfl, key⟩

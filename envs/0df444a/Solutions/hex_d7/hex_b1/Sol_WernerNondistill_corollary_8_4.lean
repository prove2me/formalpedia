-- Prove2me | solution 1 for WernerNondistill.corollary_8_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:31:51.230505+00:00
-- url     : https://prove2.me/submissions/7f06ca50-3a71-422a-bed7-031fa224fae2

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
import Definitions.hex_f4.hex_89.Def_WernerNondistill_QForm
import Theorems.hex_c6.hex_cb.Thm_WernerNondistill_theorem_8_3

open Matrix
open scoped ComplexOrder

open WernerNondistill

namespace C84aux

section gram

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A rank-two matrix has an invertible `2 × 2` compression `P A Q`. -/
lemma gram2 (A : Matrix X X ℂ) (hA : A.rank = 2) :
    ∃ (P : Matrix (Fin 2) X ℂ) (Q : Matrix X (Fin 2) ℂ), (P * A * Q).det ≠ 0 := by
  have hH : (Aᴴ * A).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  set b := hH.eigenvectorBasis with hb
  set μ := hH.eigenvalues with hμ
  set u : X → X → ℂ := fun i => ⇑(b i) with hu
  set T := Finset.univ.filter (fun i => μ i ≠ 0) with hT
  have hTc : T.card = 2 := by
    have : T.card = Fintype.card {i // μ i ≠ 0} := by rw [Fintype.card_subtype]
    rw [this, hμ, ← hH.rank_eq_card_non_zero_eigs, Matrix.rank_conjTranspose_mul_self, hA]
  obtain ⟨t1, t2, hne, hTeq⟩ := Finset.card_eq_two.mp hTc
  have hμ1 : μ t1 ≠ 0 := by
    have : t1 ∈ T := by rw [hTeq]; simp
    exact (Finset.mem_filter.mp this).2
  have hμ2 : μ t2 ≠ 0 := by
    have : t2 ∈ T := by rw [hTeq]; simp
    exact (Finset.mem_filter.mp this).2
  have horth : ∀ i j, ∑ x, star (u i x) * u j x = if i = j then 1 else 0 := by
    intro i j
    have h := orthonormal_iff_ite.mp b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    rw [← h, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_comm]; rfl
  have heig : ∀ j, (Aᴴ * A) *ᵥ u j = (μ j : ℂ) • u j := by
    intro j
    have := hH.mulVec_eigenvectorBasis j
    show (Aᴴ * A) *ᵥ ⇑(b j) = (μ j : ℂ) • ⇑(b j)
    rw [hb, this]
    ext x
    simp [hμ, Complex.real_smul]
  set v : Fin 2 → X := ![t1, t2] with hv
  set Q : Matrix X (Fin 2) ℂ := Matrix.of fun z j => u (v j) z with hQ
  set P : Matrix (Fin 2) X ℂ := Matrix.of fun i z => star ((A *ᵥ u (v i)) z) with hP
  have hentry : ∀ i j, (P * A * Q) i j = (μ (v j) : ℂ) * (if v i = v j then 1 else 0) := by
    intro i j
    have h1 : (P * A * Q) i j = star (A *ᵥ u (v i)) ⬝ᵥ (A *ᵥ u (v j)) := by
      simp only [Matrix.mul_apply, hP, hQ, Matrix.of_apply, dotProduct, Matrix.mulVec,
        Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => ?_
      ring
    rw [h1, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, heig,
      dotProduct_smul, smul_eq_mul]
    congr 1
    rw [← horth]
    simp only [dotProduct, Pi.star_apply]
  refine ⟨P, Q, ?_⟩
  rw [Matrix.det_fin_two, hentry, hentry, hentry, hentry]
  simp only [hv, Matrix.cons_val_zero, Matrix.cons_val_one, if_true, mul_one, if_neg hne,
    if_neg (Ne.symm hne), mul_zero, sub_zero]
  exact mul_ne_zero (by exact_mod_cast hμ1) (by exact_mod_cast hμ2)

lemma kron_rank {Y : Type} [Fintype Y] [DecidableEq Y] (A : Matrix X X ℂ) (B : Matrix Y Y ℂ)
    (hA : A.rank = 2) (hB : B.rank = 2) : 4 ≤ (Matrix.kroneckerMap (· * ·) A B).rank := by
  obtain ⟨P, Q, hPQ⟩ := gram2 A hA
  obtain ⟨P', Q', hPQ'⟩ := gram2 B hB
  set M := Matrix.kroneckerMap (· * ·) (P * A * Q) (P' * B * Q') with hM
  have hM' : M = Matrix.kroneckerMap (· * ·) P P' * Matrix.kroneckerMap (· * ·) A B *
      Matrix.kroneckerMap (· * ·) Q Q' := by
    rw [hM, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  have hdet : M.det ≠ 0 := by
    rw [hM, Matrix.det_kronecker]
    exact mul_ne_zero (pow_ne_zero _ hPQ) (pow_ne_zero _ hPQ')
  have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (Ne.isUnit hdet)
  have hrM : M.rank = 4 := by
    rw [Matrix.rank_of_isUnit M hunit]; simp
  have h1 : M.rank ≤ (Matrix.kroneckerMap (· * ·) A B).rank := by
    rw [hM']
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  omega

end gram

section slice2

variable {k : ℕ} {ι : Fin k → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] {m : ℕ}

/-- Two distinct rank-two factors force rank at least four. -/
lemma two_factor_rank (blk : Fin k → Fin m)
    (Cb : ∀ r : Fin m, Matrix (∀ i : {i // blk i = r}, ι i) (∀ i : {i // blk i = r}, ι i) ℂ)
    (hne : blockTensor blk Cb ≠ 0) (r s : Fin m) (hrs : r ≠ s) (hr : (Cb r).rank = 2)
    (hs : (Cb s).rank = 2) : 4 ≤ (blockTensor blk Cb).rank := by
  obtain ⟨x0, y0, hxy⟩ : ∃ x0 y0, blockTensor blk Cb x0 y0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Matrix.ext fun x y => h x y)
  set emb : (∀ i : {i // blk i = r}, ι i) × (∀ i : {i // blk i = s}, ι i) → (∀ i, ι i) :=
    fun zz i => if h : blk i = r then zz.1 ⟨i, h⟩ else if h' : blk i = s then zz.2 ⟨i, h'⟩ else x0 i
    with hemb
  set emb' : (∀ i : {i // blk i = r}, ι i) × (∀ i : {i // blk i = s}, ι i) → (∀ i, ι i) :=
    fun zz i => if h : blk i = r then zz.1 ⟨i, h⟩ else if h' : blk i = s then zz.2 ⟨i, h'⟩ else y0 i
    with hemb'
  have hsmem : s ∈ ({r} : Finset (Fin m))ᶜ := by simp [Ne.symm hrs]
  have hsplit : ∀ x y : ∀ i, ι i, blockTensor blk Cb x y =
      Cb r (fun i => x i) (fun i => y i) * (Cb s (fun i => x i) (fun i => y i) *
        ∏ t ∈ ({r} : Finset (Fin m))ᶜ \ {s}, Cb t (fun i => x i) (fun i => y i)) := by
    intro x y
    simp only [blockTensor, Matrix.of_apply]
    rw [Fintype.prod_eq_mul_prod_compl r, Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hsmem]
  set c : ℂ := ∏ t ∈ ({r} : Finset (Fin m))ᶜ \ {s}, Cb t (fun i => x0 i) (fun i => y0 i) with hc
  have hc0 : c ≠ 0 := by
    intro h0
    apply hxy
    rw [hsplit, ← hc, h0, mul_zero, mul_zero]
  have hres : ∀ zz t, t ∈ ({r} : Finset (Fin m))ᶜ \ {s} →
      (fun i : {i // blk i = t} => emb zz i) = (fun i : {i // blk i = t} => x0 i) := by
    intro zz t ht
    have htr : t ≠ r := by simp at ht; exact ht.1
    have hts : t ≠ s := by simp at ht; exact ht.2
    funext i
    have h1 : blk i.1 ≠ r := by rw [i.2]; exact htr
    have h2 : blk i.1 ≠ s := by rw [i.2]; exact hts
    simp only [hemb, dif_neg h1, dif_neg h2]
  have hres' : ∀ zz t, t ∈ ({r} : Finset (Fin m))ᶜ \ {s} →
      (fun i : {i // blk i = t} => emb' zz i) = (fun i : {i // blk i = t} => y0 i) := by
    intro zz t ht
    have htr : t ≠ r := by simp at ht; exact ht.1
    have hts : t ≠ s := by simp at ht; exact ht.2
    funext i
    have h1 : blk i.1 ≠ r := by rw [i.2]; exact htr
    have h2 : blk i.1 ≠ s := by rw [i.2]; exact hts
    simp only [hemb', dif_neg h1, dif_neg h2]
  have hr1 : ∀ zz, (fun i : {i // blk i = r} => emb zz i) = zz.1 := by
    intro zz; funext i; simp only [hemb, dif_pos i.2]
  have hr1' : ∀ zz, (fun i : {i // blk i = r} => emb' zz i) = zz.1 := by
    intro zz; funext i; simp only [hemb', dif_pos i.2]
  have hs1 : ∀ zz, (fun i : {i // blk i = s} => emb zz i) = zz.2 := by
    intro zz; funext i
    have h1 : blk i.1 ≠ r := by rw [i.2]; exact Ne.symm hrs
    simp only [hemb, dif_neg h1, dif_pos i.2]
  have hs1' : ∀ zz, (fun i : {i // blk i = s} => emb' zz i) = zz.2 := by
    intro zz; funext i
    have h1 : blk i.1 ≠ r := by rw [i.2]; exact Ne.symm hrs
    simp only [hemb', dif_neg h1, dif_pos i.2]
  have hsub : (blockTensor blk Cb).submatrix emb emb' =
      c • Matrix.kroneckerMap (· * ·) (Cb r) (Cb s) := by
    ext zz ww
    rw [Matrix.submatrix_apply, hsplit, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
      hr1, hr1', hs1, hs1']
    have : ∏ t ∈ ({r} : Finset (Fin m))ᶜ \ {s}, Cb t (fun i => emb zz i) (fun i => emb' ww i) = c := by
      rw [hc]
      refine Finset.prod_congr rfl fun t ht => ?_
      rw [hres zz t ht, hres' ww t ht]
    rw [this]; ring
  have h1 : (c • Matrix.kroneckerMap (· * ·) (Cb r) (Cb s)).rank =
      (Matrix.kroneckerMap (· * ·) (Cb r) (Cb s)).rank :=
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc0)
  have h2 := kron_rank (Cb r) (Cb s) hr hs
  have h3 : ((blockTensor blk Cb).submatrix emb emb').rank ≤ (blockTensor blk Cb).rank :=
    Matrix.rank_submatrix_le _ _ _
  rw [hsub, h1] at h3
  omega

end slice2

end C84aux

open WernerNondistill C84aux in
/-- **Corollary 8.4** (copy-irreducibility of a possible counterexample). -/
theorem solution (k : ℕ) {ι : Fin k → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) (hrank : C.rank = 2) (hneg : qForm (-1 / 2) C < 0) :
    ∀ (m : ℕ) (blk : Fin k → Fin m)
      (Cb : ∀ r : Fin m, Matrix (∀ i : {i // blk i = r}, ι i) (∀ i : {i // blk i = r}, ι i) ℂ),
      C = blockTensor blk Cb →
        ¬ (∀ r, (Cb r).rank ≤ 1) ∧
          ¬ (∃ r, (Cb r).rank = 2 ∧ Fintype.card {i // blk i = r} ≤ 2) := by
  intro m blk Cb hfac
  have hne : C ≠ 0 := by
    intro h; rw [h, Matrix.rank_zero] at hrank; norm_num at hrank
  have h83 : (∀ r : Fin m, (Cb r).rank = 2 → Fintype.card {i // blk i = r} ≤ 2) → False :=
    fun hblk => (WernerNondistill.theorem_8_3 k m blk Cb C hfac hne hrank.le hblk).2 hneg
  refine ⟨fun hall => h83 fun r hr => ?_, fun ⟨r, hr2, hcard⟩ => h83 fun s hs2 => ?_⟩
  · have := hall r; omega
  · by_cases hsr : s = r
    · subst hsr; exact hcard
    · exfalso
      have hne' : blockTensor blk Cb ≠ 0 := hfac ▸ hne
      have := two_factor_rank blk Cb hne' r s (Ne.symm hsr) hr2 hs2
      rw [← hfac] at this
      omega

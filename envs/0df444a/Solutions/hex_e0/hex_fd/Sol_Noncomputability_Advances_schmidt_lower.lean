-- Prove2me | solution 1 for Noncomputability.Advances.schmidt_lower
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:13:22.620413+00:00
-- url     : https://prove2.me/submissions/ce020ea7-d2f6-4300-88da-a72b9816a490

import Definitions.hex_e2.hex_6b.Def_NCModel
import Definitions.hex_9f.hex_2f.Def_NCAnalytic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/- Advances.Decay.SchmidtProjection -/
section
/-! Orthogonal projections onto selected eigenvectors. In particular the
nonzero spectrum of `YYᴴ` supplies a projection fixing every column of `Y`. -/

noncomputable section
namespace Noncomputability.Advances.Schmidt
open Finset Nonadditivity.Entropy
open scoped Matrix ComplexOrder

variable {E B : Type} [Fintype E] [DecidableEq E] [Fintype B]

lemma trace_conj (U : unitary (Matrix E E ℂ)) (A : Matrix E E ℂ) :
    (Unitary.conjStarAlgAut ℂ _ U A).trace = A.trace := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    Matrix.one_mul]

private def mask (s : Finset E) := Matrix.diagonal (fun i => if i ∈ s then (1 : ℂ) else 0)

private def cut (U : unitary (Matrix E E ℂ)) (s : Finset E) :=
  Unitary.conjStarAlgAut ℂ _ U (mask s)

private lemma cut_proj (U : unitary (Matrix E E ℂ)) (s : Finset E) :
    (cut U s).IsHermitian ∧ cut U s * cut U s = cut U s ∧
      (cut U s).trace = s.card ∧ (cut U s).rank ≤ s.card := by
  have hs : star (mask s) = mask s :=
    (Matrix.isHermitian_diagonal_of_self_adjoint _
      (show IsSelfAdjoint (fun i => if i ∈ s then (1 : ℂ) else 0)
        from funext fun i => by by_cases h : i ∈ s <;> simp [h])).eq
  have hi : mask s * mask s = mask s := by
    unfold mask
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · change star (cut U s) = cut U s
    rw [cut, ← map_star, hs]
  · rw [cut, ← map_mul, hi]
  · rw [cut, trace_conj, mask, Matrix.trace_diagonal,
      sum_ite_mem univ s (fun _ => (1 : ℂ)), univ_inter, sum_const, nsmul_eq_mul, mul_one]
  · rw [cut, Unitary.conjStarAlgAut_apply]
    refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
    rw [mask, Matrix.rank_diagonal, Fintype.card_subtype]
    exact card_le_card (fun i hi' => by
      by_contra h
      simpa [h] using (mem_filter.mp hi').2)

lemma support (Y : Matrix E B ℂ) :
    ∃ P : Matrix E E ℂ, P.IsHermitian ∧ P * P = P ∧ P.trace = Y.rank ∧ P * Y = Y := by
  let H := (Matrix.posSemidef_self_mul_conjTranspose Y).isHermitian
  let U := H.eigenvectorUnitary
  let s := univ.filter (fun i => H.eigenvalues i ≠ 0)
  have hcard : s.card = Y.rank := by
    rw [← Matrix.rank_self_mul_conjTranspose Y, H.rank_eq_card_non_zero_eigs,
      Fintype.card_subtype]
  have hfix : cut U s * (Y * Yᴴ) = Y * Yᴴ := by
    rw [H.spectral_theorem]
    unfold cut U
    rw [← map_mul]
    congr 1
    rw [mask, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : H.eigenvalues i = 0 <;> simp [s, h]
  obtain ⟨h₁, h₂, ht, _⟩ := cut_proj U s
  refine ⟨cut U s, h₁, h₂, ht.trans (by rw [hcard]), ?_⟩
  have h : (cut U s * Y - Y) * Yᴴ = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, hfix, sub_self]
  apply sub_eq_zero.mp
  apply Matrix.self_mul_conjTranspose_eq_zero.mp
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.mul_sub, ← Matrix.mul_assoc,
    h, Matrix.zero_mul, sub_zero]

lemma spectral_cut_trace (ρ : DensityMatrix E) (s : Finset E) :
    ∃ P : Matrix E E ℂ, P.IsHermitian ∧ P * P = P ∧ P.trace = (s.card : ℂ) ∧
      P.rank ≤ s.card ∧
      (P * ρ.matrix).trace = ↑(∑ i ∈ s, ρ.weights i) := by
  let U := ρ.positive.isHermitian.eigenvectorUnitary
  let D := Matrix.diagonal fun i => (ρ.weights i : ℂ)
  have h : ρ.matrix = Unitary.conjStarAlgAut ℂ _ U D := ρ.positive.isHermitian.spectral_theorem
  obtain ⟨h₁, h₂, ht, hr⟩ := cut_proj U s
  refine ⟨cut U s, h₁, h₂, ht, hr, ?_⟩
  rw [cut, h, ← map_mul, trace_conj, mask, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, Complex.ofReal_sum]
  conv_rhs => rw [← univ_inter s, ← sum_ite_mem]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp

lemma spectral_cut (ρ : DensityMatrix E) (s : Finset E) :
    ∃ P : Matrix E E ℂ, P.IsHermitian ∧ P * P = P ∧ P.rank ≤ s.card ∧
      (P * ρ.matrix).trace = ↑(∑ i ∈ s, ρ.weights i) := by
  obtain ⟨P, h₁, h₂, _, hr, ht⟩ := spectral_cut_trace ρ s
  exact ⟨P, h₁, h₂, hr, ht⟩

end Noncomputability.Advances.Schmidt
end
end


/- Advances.Decay.SchmidtSelection -/
section
/-! Rounding a fractional choice of eigenvectors to a subfamily of the
same size can only increase its weight if we choose the largest entries. -/

namespace Noncomputability.Advances.Schmidt
open Finset

variable {E : Type} [DecidableEq E]

private lemma top (w : E → ℝ) (u : Finset E) (k : ℕ) (hk : k ≤ u.card) :
    ∃ s : Finset E, s ⊆ u ∧ s.card = k ∧
      ∀ i ∈ s, ∀ j ∈ u, j ∉ s → w j ≤ w i := by
  induction k generalizing u with
  | zero => exact ⟨∅, empty_subset u, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨p, hp, hmax⟩ := u.exists_max_image w (card_pos.mp (by omega))
    obtain ⟨s, hsu, hk', hs⟩ := ih (u.erase p) (by rw [card_erase_of_mem hp]; omega)
    have hn : p ∉ s := fun h => (mem_erase.mp (hsu h)).1 rfl
    refine ⟨insert p s, insert_subset hp (hsu.trans (erase_subset _ _)), ?_, ?_⟩
    · rw [card_insert_of_notMem hn, hk']
    · intro i hi j hj hn'
      rcases mem_insert.mp hi with rfl | hi
      · exact hmax j hj
      · have hjp : j ≠ p := fun h => hn' (mem_insert.mpr (.inl h))
        exact hs i hi j (mem_erase.mpr ⟨hjp, hj⟩)
          (fun h => hn' (mem_insert.mpr (.inr h)))

variable [Fintype E]

/-- The diagonal of a rank-`k` orthogonal projection consists of numbers
in `[0,1]` summing to `k`. Such coefficients cannot beat a set of `k` indices. -/
lemma select (a w : E → ℝ) (k : ℕ) (hk : k ≤ Fintype.card E)
    (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1) (hw : ∀ i, 0 ≤ w i)
    (haSum : ∑ i, a i = k) :
    ∃ s : Finset E, s.card = k ∧ (∑ i, a i * w i) ≤ ∑ i ∈ s, w i := by
  obtain ⟨s, _, hcard, htop⟩ := top w univ k (by simpa using hk)
  refine ⟨s, hcard, ?_⟩
  by_cases hall : s = univ
  · rw [hall]
    exact sum_le_sum fun i _ => mul_le_of_le_one_left (hw i) (ha' i)
  obtain ⟨p, hp, hmax⟩ := sᶜ.exists_max_image w (by
    by_contra! h
    exact hall (by simpa using h))
  let t := w p
  calc
    _ ≤ ∑ i, (a i * t + if i ∈ s then w i - t else 0) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ s
      · rw [if_pos hi]
        have ht : t ≤ w i := htop i hi p (mem_univ p) (mem_compl.mp hp)
        linarith only [mul_le_of_le_one_left (sub_nonneg.mpr ht) (ha' i)]
      · rw [if_neg hi, add_zero]
        exact mul_le_mul_of_nonneg_left (hmax i (mem_compl.mpr hi)) (ha i)
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, haSum, sum_ite_mem, univ_inter, sum_sub_distrib,
        sum_const, nsmul_eq_mul, hcard]
      ring

end Noncomputability.Advances.Schmidt
end


/- Advances.Decay.Schmidt -/
section
/-!
# Schmidt truncation

Regard the coefficients of a bipartite vector as a rectangular matrix.
The Schmidt rank is the matrix rank, and the reduced state on the first
factor is the product of the matrix with its adjoint. The largest overlap
with a unit vector of rank at most `K` is attained by retaining the leading
Schmidt coefficients and normalizing.
-/

noncomputable section
namespace Noncomputability.Advances
open Nonadditivity.Entropy Finset
open scoped Matrix ComplexOrder

variable {E B : Type} [Fintype E] [Fintype B]

namespace Schmidt

lemma trace_as_sum (X Y : Matrix E B ℂ) :
    (X * Yᴴ).trace = ∑ p : E × B, X p.1 p.2 * star (Y p.1 p.2) := by
  simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]

lemma gram_as_sum (X : Matrix E B ℂ) :
    (X * Xᴴ).trace.re = ∑ p : E × B, ‖X p.1 p.2‖ ^ 2 := by
  simp only [trace_as_sum, Complex.re_sum, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Cauchy–Schwarz for the coefficient matrices. -/
lemma overlap_le (X Y : Matrix E B ℂ) :
    Complex.normSq (X * Yᴴ).trace ≤ (X * Xᴴ).trace.re * (Y * Yᴴ).trace.re := by
  rw [Complex.normSq_eq_norm_sq, trace_as_sum, gram_as_sum, gram_as_sum]
  refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq univ (fun p : E × B => ‖X p.1 p.2‖)
    (fun p => ‖Y p.1 p.2‖))
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [norm_mul, norm_star] using
    (norm_sum_le univ (fun p : E × B => X p.1 p.2 * star (Y p.1 p.2)))

lemma gram_proj (X : Matrix E B ℂ) (P : Matrix E E ℂ) (hP : P.IsHermitian)
    (hi : P * P = P) :
    (P * X * (P * X)ᴴ).trace = (P * (X * Xᴴ)).trace := by
  rw [Matrix.conjTranspose_mul, hP.eq, Matrix.mul_assoc, ← Matrix.mul_assoc X,
    ← Matrix.mul_assoc P, Matrix.trace_mul_cycle, hi]

lemma fixed_overlap (X Y : Matrix E B ℂ) (P : Matrix E E ℂ)
    (hP : P.IsHermitian) (hfix : P * Y = Y) :
    (P * X * Yᴴ).trace = (X * Yᴴ).trace := by
  have h : Yᴴ * P = Yᴴ := by
    simpa only [Matrix.conjTranspose_mul, hP.eq] using congrArg Matrix.conjTranspose hfix
  rw [Matrix.trace_mul_cycle, h, Matrix.trace_mul_comm]

variable [DecidableEq E]

private lemma diag_bounds (R : Matrix E E ℂ) (hR : R.IsHermitian) (h₂ : R * R = R) (i : E) :
    0 ≤ (R i i).re ∧ (R i i).re ≤ 1 := by
  have hpos (P : Matrix E E ℂ) (hP : P.IsHermitian) (hi : P * P = P) : 0 ≤ (P i i).re := by
    have h := Matrix.posSemidef_self_mul_conjTranspose P
    rw [hP.eq, hi] at h
    exact (Complex.nonneg_iff.mp h.diag_nonneg).1
  have hneg := hpos (1 - R) (Matrix.isHermitian_one.sub hR) (by
    rw [sub_mul, one_mul, mul_sub, mul_one, h₂, sub_self, sub_zero])
  exact ⟨hpos R hR h₂, sub_nonneg.mp (by simpa using hneg)⟩

/-- In the eigenbasis of `ρ` a projection defines a fractional selection of
eigenvectors. Its diagonal sums to its rank, so we may round it using `select`. -/
lemma projection_weight (ρ : DensityMatrix E) (P : Matrix E E ℂ)
    (hP : P.IsHermitian) (hi : P * P = P) (k : ℕ) (hk : k ≤ Fintype.card E)
    (ht : P.trace = k) :
    ∃ s : Finset E, s.card = k ∧ (P * ρ.matrix).trace.re ≤ ∑ i ∈ s, ρ.weights i := by
  let U := ρ.positive.isHermitian.eigenvectorUnitary
  let D := Matrix.diagonal fun i => (ρ.weights i : ℂ)
  let f := Unitary.conjStarAlgAut ℂ _ U
  let R := f.symm P
  have hρ : ρ.matrix = f D := ρ.positive.isHermitian.spectral_theorem
  have hf : f R = P := f.apply_symm_apply P
  have hR : R.IsHermitian := by
    change star (f.symm P) = _
    rw [← map_star, show star P = P from hP.eq]
  have hr : R * R = R := by rw [show R = f.symm P from rfl, ← map_mul, hi]
  have hb := diag_bounds R hR hr
  have hsum : ∑ i, (R i i).re = k := by
    have htR : R.trace = k := (trace_conj U R).symm.trans (hf ▸ ht : (f R).trace = k)
    simpa only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Complex.natCast_re]
      using congrArg Complex.re htR
  obtain ⟨s, hs, hle⟩ := select (fun i => (R i i).re) ρ.weights k hk
    (fun i => (hb i).1) (fun i => (hb i).2) ρ.weights_nonneg hsum
  refine ⟨s, hs, ?_⟩
  rw [← hf, hρ, ← map_mul, show f = Unitary.conjStarAlgAut ℂ _ U from rfl, trace_conj]
  simpa only [D, Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    using hle

end Schmidt
open Schmidt

variable [DecidableEq E]

/-- Any trial matrix of rank at most `K` has squared overlap bounded by the
mass of at most `K` Schmidt coefficients, times its own squared norm. -/
theorem schmidt_upper (X Y : Matrix E B ℂ) (ρ : DensityMatrix E)
    (hρ : ρ.matrix = X * Xᴴ) (K : ℕ) (hY : Y.rank ≤ K) :
    ∃ s : Finset E, s.card ≤ K ∧
      Complex.normSq (X * Yᴴ).trace ≤ (∑ i ∈ s, ρ.weights i) * (Y * Yᴴ).trace.re := by
  obtain ⟨P, hP, hi, ht, hfix⟩ := support Y
  obtain ⟨s, hs, hw⟩ := projection_weight ρ P hP hi Y.rank Y.rank_le_card_height ht
  refine ⟨s, hs.le.trans hY, ?_⟩
  have h := overlap_le (P * X) Y
  rw [fixed_overlap X Y P hP hfix, gram_proj X P hP hi, ← hρ] at h
  exact h.trans (mul_le_mul_of_nonneg_right hw
    (Complex.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose Y).trace_nonneg).1)

/-- The normalized truncation to any positive-mass subset attains that mass. -/
theorem schmidt_lower (X : Matrix E B ℂ) (ρ : DensityMatrix E)
    (hρ : ρ.matrix = X * Xᴴ) (s : Finset E) (hs : 0 < ∑ i ∈ s, ρ.weights i) :
    ∃ Y : Matrix E B ℂ, Y.rank ≤ s.card ∧ (Y * Yᴴ).trace = 1 ∧
      Complex.normSq (X * Yᴴ).trace = ∑ i ∈ s, ρ.weights i := by
  obtain ⟨P, hP, hi, hr, hw⟩ := spectral_cut ρ s
  let t := Real.sqrt (∑ i ∈ s, ρ.weights i)
  have ht : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne'
  have ht₂ : t * t = ∑ i ∈ s, ρ.weights i := Real.mul_self_sqrt hs.le
  have hgram : (P * X * (P * X)ᴴ).trace = (t : ℂ) * t := by
    rw [gram_proj X P hP hi, ← hρ, hw, ← Complex.ofReal_mul, ht₂]
  have hcross : (X * (P * X)ᴴ).trace = (t : ℂ) * t := by
    rw [Matrix.conjTranspose_mul, hP.eq, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
      ← hρ, hw, ← Complex.ofReal_mul, ht₂]
  refine ⟨P * ((t : ℂ)⁻¹ • X), (Matrix.rank_mul_le_left _ _).trans hr, ?_, ?_⟩
  · rw [Matrix.mul_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, hgram]
    simp only [smul_eq_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal]
    field_simp
  · rw [Matrix.mul_smul, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.trace_smul,
      hcross]
    simp only [smul_eq_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal,
      inv_mul_cancel_left₀ ht, Complex.normSq_ofReal, ht₂]

end Noncomputability.Advances
end
end

open Nonadditivity.Entropy
open scoped Matrix

theorem solution : ∀ {E B : Type} [Fintype E] [Fintype B] [DecidableEq E] (X : Matrix E B ℂ) (ρ : DensityMatrix E)
    (hρ : ρ.matrix = X * Xᴴ) (s : Finset E) (hs : 0 < ∑ i ∈ s, ρ.weights i),
    ∃ Y : Matrix E B ℂ, Y.rank ≤ s.card ∧ (Y * Yᴴ).trace = 1 ∧
      Complex.normSq (X * Yᴴ).trace = ∑ i ∈ s, ρ.weights i :=
  @Noncomputability.Advances.schmidt_lower

-- Prove2me | solution 1 for DiazModulus.dalag_prop_12_2_second
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-11-30T06:48:33.459376+00:00
-- url     : https://prove2.me/submissions/f4d478e0-af73-40bc-8151-56a1a15c6569

import Mathlib
import Definitions.hex_38.hex_06.Def_DiazModulus
import Theorems.hex_cc.hex_95.Thm_DiazModulus_matrix_exists_rank_normal_form
import Theorems.hex_ba.hex_68.Thm_DiazModulus_dalag_prop_12_5_matrix

open Complex ComplexConjugate

/-! # DALAG Proposition 12.2, the second proof (k with enough elements)

Let `x₁, …, xₙ ∈ K` be algebraically independent over `k`, `M = Σ xₗ Mₗ` with `Mₗ` matrices over `k`, and `N` of
largest rank `r` in the `k`-span `T` of the `Mₗ`. The printed proof assumes `k` infinite; it uses only that `k` has
more than `r` elements, which is the hypothesis here (every infinite field has it). Then `M` is `k`-equivalent to a
block matrix `(A B; C 0)` with `A` a regular `r × r` matrix.

Choose invertible `P`, `Q` over `k` with `P N Q = (I_r 0; 0 0)`; then `r` is the rank of `N`. By Proposition 12.5 in
matrix form, every `P Mₗ Q` has a zero block in the rows and columns of index at least `r`, hence so has
`P M Q = Σ xₗ P Mₗ Q`. Its upper-left corner `A` is the value at `x` of the polynomial matrix `Ã = Σ Xₗ (P Mₗ Q)₁₁`.
Writing `N = Σ uₗ Mₗ` with `u ∈ kⁿ`, `Ã(u)` is the corner of `P N Q`, the identity, so `det Ã` is a non-zero
polynomial; the `xₗ` being algebraically independent, `det A = (det Ã)(x) ≠ 0`. -/

namespace RC12_Second
open DiazModulus

/-- The normal form `(I_r 0; 0 0)` has rank `r`. -/
theorem rank_normal_form {k : Type*} [Field k] {s t r : ℕ} (hrs : r ≤ s) (hrt : r ≤ t)
    (J : Matrix (Fin s) (Fin t) k) (hJ : ∀ i j, J i j = if i.val = j.val ∧ i.val < r then 1 else 0) :
    J.rank = r := by
  classical
  apply le_antisymm
  · let A : Matrix (Fin s) (Fin r) k := fun i a => if i.val = a.val then 1 else 0
    let B : Matrix (Fin r) (Fin t) k := fun a j => if a.val = j.val then 1 else 0
    have hJAB : J = A * B := by
      ext i j
      rw [hJ, Matrix.mul_apply]
      by_cases h : i.val = j.val ∧ i.val < r
      · rw [if_pos h, Finset.sum_eq_single ⟨i.val, h.2⟩]
        · simp [A, B, h.1]
        · intro b _ hb
          simp only [A, B]
          rw [if_neg (fun h' => hb (Fin.ext h'.symm)), zero_mul]
        · simp
      · rw [if_neg h]
        refine (Finset.sum_eq_zero fun a _ => ?_).symm
        simp only [A, B]
        split_ifs with h1 h2
        · exact absurd ⟨h1.trans h2, h1 ▸ a.isLt⟩ h
        · simp
        · simp
        · simp
    rw [hJAB]
    exact (Matrix.rank_mul_le_right A B).trans (Matrix.rank_le_height B)
  · have hsub : J.submatrix (Fin.castLE hrs) (Fin.castLE hrt) = 1 := by
      ext a b
      simp [hJ, Matrix.one_apply, Fin.ext_iff]
    calc r = (1 : Matrix (Fin r) (Fin r) k).rank := by simp
      _ = (J.submatrix (Fin.castLE hrs) (Fin.castLE hrt)).rank := by rw [hsub]
      _ ≤ J.rank := Matrix.rank_submatrix_le _ _ _

end RC12_Second

open DiazModulus RC12_Second in
theorem solution {k K : Type*} [Field k] [Field K] [Algebra k K] {n s t : ℕ}
    (x : Fin n → K) (hx : AlgebraicIndependent k x) (Mc : Fin n → Matrix (Fin s) (Fin t) k)
    (M : Matrix (Fin s) (Fin t) K) (hMN : M = ∑ l, x l • (Mc l).map (algebraMap k K))
    (N : Matrix (Fin s) (Fin t) k) (hN : N ∈ Submodule.span k (Set.range Mc))
    (hmax : ∀ A ∈ Submodule.span k (Set.range Mc), A.rank ≤ N.rank)
    (hk : (N.rank : Cardinal) < Cardinal.mk k) :
    ∃ (r : ℕ) (hrs : r ≤ s) (hrt : r ≤ t) (P : Matrix (Fin s) (Fin s) k)
        (Q : Matrix (Fin t) (Fin t) k), r = N.rank ∧ IsUnit P.det ∧ IsUnit Q.det ∧
        (∀ (i : Fin s) (j : Fin t), r ≤ i.val → r ≤ j.val →
          (P.map (algebraMap k K) * M * Q.map (algebraMap k K)) i j = 0) ∧
        IsUnit ((P.map (algebraMap k K) * M * Q.map (algebraMap k K)).submatrix
          (Fin.castLE hrs) (Fin.castLE hrt)).det := by
  classical
  obtain ⟨r, P, Q, hrs, hrt, hP, hQ, hPNQ⟩ := DiazModulus.matrix_exists_rank_normal_form N
  -- the block size is the rank of N
  have hrN : r = N.rank := by
    have h1 : (P * N * Q).rank = N.rank := by
      rw [Matrix.rank_mul_eq_left_of_isUnit_det Q (P * N) hQ,
        Matrix.rank_mul_eq_right_of_isUnit_det P N hP]
    rw [← h1, rank_normal_form hrs hrt _ hPNQ]
  -- Prop. 12.5, matrix form: every P Mₗ Q has the zero block
  have hz : ∀ l (i : Fin s) (j : Fin t), r ≤ i.val → r ≤ j.val → (P * Mc l * Q) i j = 0 := fun l =>
    DiazModulus.dalag_prop_12_5_matrix (Submodule.span k (Set.range Mc)) N hN hmax hk r P Q hP hQ hPNQ
      (Mc l) (Submodule.subset_span ⟨l, rfl⟩)
  have hentry : ∀ i j, (P.map (algebraMap k K) * M * Q.map (algebraMap k K)) i j =
      ∑ l, x l * algebraMap k K ((P * Mc l * Q) i j) := by
    intro i j
    have hconj : P.map (algebraMap k K) * M * Q.map (algebraMap k K) =
        ∑ l, x l • (P * Mc l * Q).map (algebraMap k K) := by
      rw [hMN, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.map_mul, Matrix.map_mul]
    rw [hconj, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  refine ⟨r, hrs, hrt, P, Q, hrN, hP, hQ, fun i j hi hj => ?_, ?_⟩
  · rw [hentry]
    exact Finset.sum_eq_zero fun l _ => by rw [hz l i j hi hj, map_zero, mul_zero]
  · -- A = Ã(x) with Ã = Σ Xₗ (P Mₗ Q)₁₁ over k[X]; Ã(u) = I_r, so det Ã ≠ 0, so det A ≠ 0
    let At : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n) k) := fun a b =>
      ∑ l, MvPolynomial.X l * MvPolynomial.C ((P * Mc l * Q) (Fin.castLE hrs a) (Fin.castLE hrt b))
    have hAx : (MvPolynomial.aeval x).toRingHom.mapMatrix At =
        (P.map (algebraMap k K) * M * Q.map (algebraMap k K)).submatrix (Fin.castLE hrs)
          (Fin.castLE hrt) := by
      ext a b
      show MvPolynomial.aeval x (At a b) = _
      rw [Matrix.submatrix_apply, hentry]
      simp only [At, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hN
    have hAu : (MvPolynomial.eval u).mapMatrix At = 1 := by
      ext a b
      have hNe : (P * N * Q) (Fin.castLE hrs a) (Fin.castLE hrt b) =
          ∑ l, u l * (P * Mc l * Q) (Fin.castLE hrs a) (Fin.castLE hrt b) := by
        rw [← hu, Matrix.mul_sum, Matrix.sum_mul]
        simp [Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_mul]
      show MvPolynomial.eval u (At a b) = (1 : Matrix (Fin r) (Fin r) k) a b
      simp only [At, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
      rw [← hNe, hPNQ]
      simp [Matrix.one_apply, Fin.ext_iff]
    have hdet0 : At.det ≠ 0 := by
      intro h
      have := RingHom.map_det (MvPolynomial.eval u) At
      rw [h, map_zero, hAu, Matrix.det_one] at this
      exact zero_ne_one this
    have hdetx : MvPolynomial.aeval x At.det ≠ 0 := fun h => hdet0 (algebraicIndependent_iff.1 hx _ h)
    rw [← hAx, ← RingHom.map_det]
    exact isUnit_iff_ne_zero.2 hdetx

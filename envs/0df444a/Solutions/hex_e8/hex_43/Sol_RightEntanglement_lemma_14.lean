-- Prove2me | solution 1 for RightEntanglement.lemma_14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:04:35.302052+00:00
-- url     : https://prove2.me/submissions/13fc1bfd-4774-4afc-9075-9fff3549d122

import Definitions.hex_b3.hex_c2.Def_RightEntanglement_Games

open scoped ComplexOrder
open RightEntanglement
open Matrix

/-- `D X + X D = 0` with `D` positive definite forces `X = 0`. -/
private lemma anticomm_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (D X : Matrix ι ι ℂ)
    (hD : D.PosDef) (h : D * X + X * D = 0) : X = 0 := by
  have hH := hD.isHermitian
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  set L : Matrix ι ι ℂ := diagonal (RCLike.ofReal ∘ hH.eigenvalues) with hL
  have hspec : D = U * L * star U := by
    have := hH.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  set Y := star U * X * U with hY
  have hLY : L * Y + Y * L = star U * (D * X + X * D) * U := by
    rw [hspec, hY]
    have e1 : star U * (U * L * star U * X + X * (U * L * star U)) * U =
        (star U * U) * L * (star U * X * U) + (star U * X * U) * L * (star U * U) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [e1, hUU, Matrix.one_mul, Matrix.mul_one]
  rw [h, Matrix.mul_zero, Matrix.zero_mul] at hLY
  have hY0 : Y = 0 := by
    ext i j
    have := congrFun (congrFun hLY i) j
    simp only [hL, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply,
      Matrix.zero_apply] at this
    have hpos : (0 : ℝ) < hH.eigenvalues i + hH.eigenvalues j :=
      add_pos (hD.eigenvalues_pos i) (hD.eigenvalues_pos j)
    have h2 : ((hH.eigenvalues i + hH.eigenvalues j : ℝ) : ℂ) * Y i j = 0 := by
      push_cast
      rw [add_mul]
      rw [mul_comm (Y i j) _] at this
      simpa using this
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exfalso
      have : (hH.eigenvalues i + hH.eigenvalues j : ℝ) = 0 := by exact_mod_cast h3
      linarith
    · simpa using h3
  have hX : X = U * Y * star U := by
    rw [hY]
    have : U * (star U * X * U) * star U = (U * star U) * X * (U * star U) := by
      simp only [Matrix.mul_assoc]
    rw [this, hUU', Matrix.one_mul, Matrix.mul_one]
  rw [hX, hY0, Matrix.mul_zero, Matrix.zero_mul]

/-- Lemma 14 (weighted component matching), arXiv:2610.06512v1, p. 20. Let `D > 0` (positive
definite) on the finite-dimensional Hilbert space `ℂ^ι`, let `{E_α}_{α ∈ A}`, `{F_β}_{β ∈ B}` be
POVMs on it and `S ⊆ A`, `T ⊆ B`. If `E_α D F_β = 0` whenever `α ∈ S, β ∉ T` or `α ∉ S, β ∈ T`, then
`∑_{α ∈ S} E_α = ∑_{β ∈ T} F_β =: P`, and `P` is a projection commuting with `D`. -/
theorem solution {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
    (D : Matrix ι ι ℂ) (hD : D.PosDef) (E : α → Matrix ι ι ℂ) (F : β → Matrix ι ι ℂ)
    (hE : IsPOVM E) (hF : IsPOVM F) (S : Finset α) (T : Finset β)
    (h : ∀ a b, (a ∈ S ∧ b ∉ T) ∨ (a ∉ S ∧ b ∈ T) → E a * D * F b = 0) :
    ∑ a ∈ S, E a = ∑ b ∈ T, F b ∧ IsStarProjection (∑ a ∈ S, E a) ∧
      Commute (∑ a ∈ S, E a) D := by
  classical
  set P := ∑ a ∈ S, E a with hP
  set Q := ∑ b ∈ T, F b with hQ
  have hPc : 1 - P = ∑ a ∈ Sᶜ, E a := by
    rw [← hE.2, ← Finset.sum_add_sum_compl S E, hP]; abel
  have hQc : 1 - Q = ∑ b ∈ Tᶜ, F b := by
    rw [← hF.2, ← Finset.sum_add_sum_compl T F, hQ]; abel
  have h1 : P * D * (1 - Q) = 0 := by
    rw [hQc, Matrix.mul_sum]
    refine Finset.sum_eq_zero (fun b hb => ?_)
    rw [hP, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_eq_zero (fun a ha => ?_)
    exact h a b (Or.inl ⟨ha, Finset.mem_compl.mp hb⟩)
  have h2 : (1 - P) * D * Q = 0 := by
    rw [hPc, hQ, Matrix.mul_sum]
    refine Finset.sum_eq_zero (fun b hb => ?_)
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_eq_zero (fun a ha => ?_)
    exact h a b (Or.inr ⟨Finset.mem_compl.mp ha, hb⟩)
  have hPD : P * D = D * Q := by
    have e1 : P * D = P * D * Q := by
      rw [Matrix.mul_sub, Matrix.mul_one] at h1; exact sub_eq_zero.mp h1
    have e2 : D * Q = P * D * Q := by
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul] at h2; exact sub_eq_zero.mp h2
    rw [e1, e2]
  have hPH : Pᴴ = P := by
    rw [hP, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun a _ => (hE.1 a).isHermitian)
  have hQH : Qᴴ = Q := by
    rw [hQ, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun b _ => (hF.1 b).isHermitian)
  have hDH : Dᴴ = D := hD.isHermitian
  have hDP : D * P = Q * D := by
    have := congrArg Matrix.conjTranspose hPD
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPH, hQH, hDH] at this
    exact this
  have hPD2 : P * (D * D) = (D * D) * P := by
    calc P * (D * D) = (P * D) * D := by rw [Matrix.mul_assoc]
      _ = (D * Q) * D := by rw [hPD]
      _ = D * (Q * D) := by rw [Matrix.mul_assoc]
      _ = D * (D * P) := by rw [hDP]
      _ = (D * D) * P := by rw [Matrix.mul_assoc]
  have hcomm : P * D = D * P := by
    have hX := anticomm_zero D (P * D - D * P) hD (by
      have e : D * (P * D - D * P) + (P * D - D * P) * D = P * (D * D) - (D * D) * P := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        abel
      rw [e, hPD2, sub_self])
    exact sub_eq_zero.mp hX
  have hu := hD.isUnit
  have hPQ : P = Q := by
    have : (P - Q) * D = 0 := by
      rw [Matrix.sub_mul, hcomm, hDP, sub_self]
    exact sub_eq_zero.mp ((hu.mul_left_eq_zero).mp this)
  have hidem : P * P = P := by
    have h1' : P * D * (1 - P) = 0 := by rw [← hPQ] at h1; exact h1
    rw [hcomm, Matrix.mul_assoc] at h1'
    have h3 : P * (1 - P) = 0 := (hu.mul_right_eq_zero).mp h1'
    rw [Matrix.mul_sub, Matrix.mul_one] at h3
    exact (sub_eq_zero.mp h3).symm
  refine ⟨hPQ, ⟨hidem, hPH⟩, hcomm⟩

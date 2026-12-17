-- Prove2me | solution 1 for ShadowIncapacity.lemma_S11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:22:01.776483+00:00
-- url     : https://prove2.me/submissions/a24d2059-d880-4fd1-9180-34d656310b30

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders
import Definitions.hex_62.hex_72.Def_ShadowIncapacity_Qutrit

open ShadowIncapacity
open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

@[simp] private lemma b4_00 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 0 0 = α := rfl
@[simp] private lemma b4_01 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 0 1 = u 0 := rfl
@[simp] private lemma b4_02 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 0 2 = u 1 := rfl
@[simp] private lemma b4_03 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 0 3 = u 2 := rfl
@[simp] private lemma b4_10 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 1 0 = v 0 := rfl
@[simp] private lemma b4_11 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 1 1 = Cm 0 0 := rfl
@[simp] private lemma b4_12 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 1 2 = Cm 0 1 := rfl
@[simp] private lemma b4_13 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 1 3 = Cm 0 2 := rfl
@[simp] private lemma b4_20 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 2 0 = v 1 := rfl
@[simp] private lemma b4_21 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 2 1 = Cm 1 0 := rfl
@[simp] private lemma b4_22 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 2 2 = Cm 1 1 := rfl
@[simp] private lemma b4_23 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 2 3 = Cm 1 2 := rfl
@[simp] private lemma b4_30 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 3 0 = v 2 := rfl
@[simp] private lemma b4_31 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 3 1 = Cm 2 0 := rfl
@[simp] private lemma b4_32 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 3 2 = Cm 2 1 := rfl
@[simp] private lemma b4_33 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 3 3 = Cm 2 2 := rfl
@[simp] private lemma kr0 : krausΛ 0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 : Op (Fin 3)) := rfl
@[simp] private lemma kr1 : krausΛ 1 = (1 / 2 : ℂ) • epsOp 0 := rfl
@[simp] private lemma kr2 : krausΛ 2 = (1 / 2 : ℂ) • epsOp 1 := rfl
@[simp] private lemma kr3 : krausΛ 3 = (1 / 2 : ℂ) • epsOp 2 := rfl


private lemma tr_single (K L : Op (Fin 3)) (a a' : Fin 3) :
    (K * Matrix.single a a' 1 * Lᴴ).trace = ∑ i, K i a * star (L i a') := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]

private lemma hsAdj_Λc (Z : Op (Fin 4)) (a a' : Fin 3) :
    hsAdj Λc Z a a' = ∑ b : Fin 4, ∑ b' : Fin 4, ∑ i : Fin 3,
      star (krausΛ b i a) * krausΛ b' i a' * Z b b' := by
  simp only [hsAdj, Λc, Matrix.of_apply, tr_single]
  simp [Finset.sum_mul, star_sum, mul_comm, Finset.mul_sum]

private lemma kr0' : krausΛ 0 = (((Real.sqrt 2 : ℝ) : ℂ) / 2) • (1 : Op (Fin 3)) := by
  rw [kr0]
  congr 1
  have h : Real.sqrt 2 ≠ 0 := by positivity
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  push_cast
  field_simp
  exact_mod_cast h2.symm

set_option maxHeartbeats 4000000 in
private lemma part3 (Y : Op (Fin 3)) : hsAdj Λc (Jsh Y) = Λ Y := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow]; simp
  ext a a'
  rw [hsAdj_Λc]
  fin_cases a <;> fin_cases a' <;>
  simp [-kr0, kr0', -nsmul_eq_mul, two_nsmul, map_ofNat, Fin.sum_univ_four, Fin.sum_univ_three,
    Matrix.one_apply, epsOp, levi, Jsh, avec, Λ, Matrix.trace] <;> ring_nf <;> simp [hs] <;> ring_nf

private lemma part4 (Y : Op (Fin 3)) : hsAdj Λ Y = Λ Y := by
  ext a a'
  simp only [hsAdj, Λ, Matrix.of_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  fin_cases a <;> fin_cases a' <;>
  simp [Matrix.single_apply, Matrix.one_apply, map_ofNat, Fin.sum_univ_three] <;> ring_nf

private lemma jsh_add (X Y : Op (Fin 3)) : Jsh (X + Y) = Jsh X + Jsh Y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Jsh, avec, trace, Fin.sum_univ_three] <;> ring_nf

private lemma jsh_smul (c : ℂ) (X : Op (Fin 3)) : Jsh (c • X) = c • Jsh X := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Jsh, avec, trace, Fin.sum_univ_three] <;> ring_nf

private lemma jsh_adj (X : Op (Fin 3)) : Jsh Xᴴ = (Jsh X)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-nsmul_eq_mul, two_nsmul, map_ofNat, Jsh, avec, trace, Fin.sum_univ_three] <;> ring_nf

private lemma part6 : ¬ (∀ Y : Op (Fin 3), Y.PosSemidef → (Jsh Y).PosSemidef) := by
  intro h
  have hY : (Matrix.diagonal ![(1 : ℂ), 0, 0]).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i; fin_cases i <;> simp
  have h1 := (h _ hY).diag_nonneg (i := 1)
  simp [-nsmul_eq_mul, two_nsmul, Jsh, avec, Matrix.trace, Fin.sum_univ_three, Matrix.diagonal,
    ] at h1
  rw [Complex.le_def] at h1
  norm_num at h1

set_option maxHeartbeats 8000000 in
private lemma part5 (X : Op (Fin 3)) : hsAdj Jsh (Λc X) = Λ X := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow]; simp
  ext a a'
  simp only [hsAdj, Matrix.of_apply, Fin.sum_univ_four]
  fin_cases a <;> fin_cases a' <;>
  simp [-kr0, kr0', -nsmul_eq_mul, two_nsmul, map_ofNat, Fin.sum_univ_three,
    Matrix.one_apply, epsOp, levi, Jsh, avec, Λ, Λc, Matrix.trace, Matrix.mul_apply,
    Matrix.single_apply] <;> ring_nf <;> simp [hs] <;> ring_nf


/-- **Lemma S11** (Exact observable reconstruction; arXiv:2607.24693v3, p. S15). The map `J` of
Eq. (S73) is complex-linear and adjoint preserving, `J(Y†) = J(Y)†`, and satisfies
`(Λ^c)† ∘ J = Λ† = Λ` (S74); equivalently `J† ∘ Λ^c = Λ` (S75). The map `J` is not positive. -/
theorem solution :
    IsCLinear Jsh ∧ IsAdjPres Jsh ∧
    (∀ Y : Op (Fin 3), hsAdj Λc (Jsh Y) = Λ Y) ∧ (∀ Y : Op (Fin 3), hsAdj Λ Y = Λ Y) ∧
    (∀ X : Op (Fin 3), hsAdj Jsh (Λc X) = Λ X) ∧
    ¬ (∀ Y : Op (Fin 3), Y.PosSemidef → (Jsh Y).PosSemidef) :=
  ⟨⟨jsh_add, jsh_smul⟩, jsh_adj, part3, part4, part5, part6⟩

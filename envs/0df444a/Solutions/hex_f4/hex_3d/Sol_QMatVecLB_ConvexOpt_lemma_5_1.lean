-- Prove2me | solution 1 for QMatVecLB.ConvexOpt.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:33:47.563221+00:00
-- url     : https://prove2.me/submissions/d6f9fc03-dbf8-4bcb-b1b6-49fdbddce8d2

import Mathlib
import Definitions.hex_b5.hex_52.Def_QMatVecLB_ConvexOpt_Calculus

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false

open QMatVecLB.ConvexOpt

namespace QMatVecLBConvexOptLemma51

/-- Entries of a point `X + t E_{ab}` on the coordinate line through `X`. -/
private lemma line_apply {n : ℕ} (X : RMat n) (a b i j : Fin n) (t : ℝ) :
    (X + t • matrixUnit (a, b)) i j = X i j + t * matrixUnit (a, b) i j := rfl

/-- The `(a, b)` entry of the coordinate direction `E_{ab}` is `1`. -/
private lemma matrixUnit_self {n : ℕ} (a b : Fin n) : matrixUnit (a, b) a b = 1 := by
  unfold matrixUnit
  exact if_pos rfl

/-- Every other entry of `E_{ab}` vanishes. -/
private lemma matrixUnit_of_ne {n : ℕ} (a b i j : Fin n) (h : i ≠ a ∨ j ≠ b) :
    matrixUnit (a, b) i j = 0 := by
  unfold matrixUnit
  rcases h with h | h
  · exact if_neg (fun h' => h (congrArg Prod.fst h'))
  · exact if_neg (fun h' => h (congrArg Prod.snd h'))

/-- Summing against the coordinate direction `E_{ab}` evaluates at `(a, b)`. -/
private lemma sum_mul_matrixUnit {n : ℕ} (a b : Fin n) (g : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, g i j * matrixUnit (a, b) i j = g a b := by
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · rw [matrixUnit_self, mul_one]
  · intro j _ hj
    rw [matrixUnit_of_ne a b a j (Or.inr hj), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ b) h
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    rw [matrixUnit_of_ne a b i j (Or.inl hi), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- The quadratic form `⟨X, X⟩` along a coordinate line:
`⟨X + t E_{ab}, X + t E_{ab}⟩ = ⟨X, X⟩ + 2 t X_{ab} + t²`. -/
private lemma matrixPair_line {n : ℕ} (X : RMat n) (a b : Fin n) (t : ℝ) :
    matrixPair (X + t • matrixUnit (a, b)) (X + t • matrixUnit (a, b)) =
      matrixPair X X + 2 * t * X a b + t ^ 2 := by
  have h : ∀ i j : Fin n,
      (X + t • matrixUnit (a, b)) i j * (X + t • matrixUnit (a, b)) i j =
        X i j * X i j +
          (2 * t * X i j + t ^ 2 * matrixUnit (a, b) i j) * matrixUnit (a, b) i j := by
    intro i j
    rw [line_apply]
    ring
  unfold matrixPair
  simp only [h, Finset.sum_add_distrib]
  rw [sum_mul_matrixUnit a b (fun i j => 2 * t * X i j + t ^ 2 * matrixUnit (a, b) i j),
    matrixUnit_self]
  ring

/-- The derivative of the Gaussian kernel along the coordinate line through `X` in the
direction `E_{ab}`, at the base point: it equals `-X_{ab}` times the kernel. -/
private lemma hasDerivAt_gaussianKernel_line {n : ℕ} (X : RMat n) (a b : Fin n) :
    HasDerivAt (fun t : ℝ => gaussianKernel (X + t • matrixUnit (a, b)))
      (-(X a b) * gaussianKernel X) 0 := by
  have hfun : (fun t : ℝ => gaussianKernel (X + t • matrixUnit (a, b))) =
      fun t : ℝ => Real.exp (-(matrixPair X X + 2 * t * X a b + t ^ 2) / 2) := by
    funext t
    unfold gaussianKernel
    rw [matrixPair_line]
  have hinner : HasDerivAt (fun t : ℝ => -(matrixPair X X + 2 * t * X a b + t ^ 2) / 2)
      (-(X a b)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).congr_deriv (by norm_num)
    have h3 : HasDerivAt
        (fun t : ℝ => -(X a b) * t + -(1 / 2) * t ^ 2 + -(matrixPair X X) / 2)
        (-(X a b) * 1 + -(1 / 2) * 0) 0 :=
      ((h1.const_mul _).add (h2.const_mul _)).add_const _
    have hf : (fun t : ℝ => -(matrixPair X X + 2 * t * X a b + t ^ 2) / 2) =
        fun t : ℝ => -(X a b) * t + -(1 / 2) * t ^ 2 + -(matrixPair X X) / 2 := by
      funext t
      ring
    have hv : -(X a b) * 1 + -(1 / 2) * 0 = -(X a b) := by ring
    rw [hf]
    exact h3.congr_deriv hv
  have hval : Real.exp (-(matrixPair X X + 2 * 0 * X a b + 0 ^ 2) / 2) * -(X a b) =
      -(X a b) * gaussianKernel X := by
    have h0 : -(matrixPair X X + 2 * 0 * X a b + 0 ^ 2) / 2 = -matrixPair X X / 2 := by ring
    unfold gaussianKernel
    rw [h0, mul_comm]
  rw [hfun]
  exact hinner.exp.congr_deriv hval

/-- Iterated coordinate derivatives of the Gaussian kernel taken in pairwise distinct rows:
each derivative `∂/∂X_{i, σ i}` contributes the factor `-X_{i, σ i}`. -/
private lemma foldr_coordDerivative_gaussianKernel {n : ℕ} (σ : Fin n → Fin n) :
    ∀ L : List (Fin n), L.Nodup →
      L.foldr (fun i G => coordDerivative (i, σ i) G) gaussianKernel =
        fun X : RMat n => (L.map (fun i => -(X i (σ i)))).prod * gaussianKernel X := by
  intro L
  induction L with
  | nil =>
    intro _
    funext X
    rw [List.foldr_nil, List.map_nil, List.prod_nil, one_mul]
  | cons a L ih =>
    intro hnd
    have ha : a ∉ L := (List.nodup_cons.mp hnd).1
    have hL : L.Nodup := (List.nodup_cons.mp hnd).2
    rw [List.foldr_cons, ih hL]
    funext X
    -- the polynomial prefactor does not involve row `a`, so it is constant along the line
    have hconst : ∀ t : ℝ,
        (L.map (fun i => -((X + t • matrixUnit (a, σ a)) i (σ i)))).prod =
          (L.map (fun i => -(X i (σ i)))).prod := by
      intro t
      congr 1
      apply List.map_congr_left
      intro i hi
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      rw [line_apply, matrixUnit_of_ne a (σ a) i (σ i) (Or.inl hia), mul_zero, add_zero]
    have hd : HasDerivAt
        (fun t : ℝ => (L.map (fun i => -((X + t • matrixUnit (a, σ a)) i (σ i)))).prod *
          gaussianKernel (X + t • matrixUnit (a, σ a)))
        ((L.map (fun i => -(X i (σ i)))).prod * (-(X a (σ a)) * gaussianKernel X)) 0 := by
      simp only [hconst]
      exact (hasDerivAt_gaussianKernel_line X a (σ a)).const_mul _
    -- `coordDerivative` is the line derivative, i.e. the derivative at `t = 0` along the line
    have key : coordDerivative (a, σ a)
        (fun X : RMat n => (L.map (fun i => -(X i (σ i)))).prod * gaussianKernel X) X =
        (L.map (fun i => -(X i (σ i)))).prod * (-(X a (σ a)) * gaussianKernel X) := hd.deriv
    rw [key, List.map_cons, List.prod_cons]
    ring

end QMatVecLBConvexOptLemma51

open QMatVecLBConvexOptLemma51

attribute [local instance] Classical.propDecidable

theorem solution (n : ℕ) (X : RMat n) :
    cayley gaussianKernel X = (-1 : ℝ)^n * X.det * gaussianKernel X := by
  -- the term of the Cayley operator attached to a permutation `σ`
  have hσ : ∀ σ : Equiv.Perm (Fin n),
      ((List.finRange n).foldr (fun i G => coordDerivative (i, σ i) G) gaussianKernel) X =
        (-1 : ℝ) ^ n * (∏ i, Xᵀ (σ i) i) * gaussianKernel X := by
    intro σ
    rw [foldr_coordDerivative_gaussianKernel (⇑σ) (List.finRange n) (List.nodup_finRange n)]
    show ((List.finRange n).map (fun i => -(X i (σ i)))).prod * gaussianKernel X = _
    rw [← Fin.prod_univ_def, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    rfl
  unfold cayley
  simp only [hσ, smul_eq_mul]
  -- Leibniz formula for the determinant of the transpose
  rw [← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  ring

-- Prove2me | solution 1 for MixedTomoReduction.sos_applications
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:46:15.939166+00:00
-- url     : https://prove2.me/submissions/b24c1d22-cce3-4784-a638-92f1c214aeed

import Mathlib
import Definitions.hex_a6.hex_cd.Def_MixedTomoReduction_Tensor

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

open MixedTomoReduction

namespace SoSAux

variable {a : Type} [Fintype a] [DecidableEq a]

/-- Sums over two registers are double sums. -/
lemma sum_word2 (f : Word a 2 → ℂ) : ∑ i, f i = ∑ p, ∑ q, f ![p, q] := by
  rw [← (piFinTwoEquiv (fun _ => a)).symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- `tr((A ⊗ B)(C ⊗ D)) = tr(AC) tr(BD)`. -/
lemma trace_tensor2_mul (A B C D : Op a) :
    (tensor2 A B * tensor2 C D).trace = (A * C).trace * (B * D).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensor2]
  rw [sum_word2]
  simp_rw [sum_word2 (fun k => A _ (k 0) * B _ (k 1) * (C (k 0) _ * D (k 1) _))]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
  ring

/-- `tr(SWAP (X ⊗ X)) = tr(X X)`. -/
lemma trace_swap_tensor2 (X : Op a) :
    (swapOp a * tensor2 X X).trace = (X * X).trace := by
  have hrow : ∀ i j : Word a 2, (swapOp a * tensor2 X X) i j =
      tensor2 X X (i ∘ (Equiv.swap (0 : Fin 2) 1)) j := by
    intro i j
    simp only [swapOp, permMatrix, Matrix.mul_apply]
    rw [Finset.sum_eq_single (i ∘ (Equiv.swap (0 : Fin 2) 1))]
    · rw [if_pos]
      · ring
      · funext x; simp [Function.comp, Equiv.symm_swap]
    · intro k _ hk
      rw [if_neg]
      · ring
      · intro h
        apply hk
        rw [h]
        funext x
        simp [Function.comp, Equiv.symm_swap]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [Matrix.trace, Matrix.diag, hrow]
  rw [sum_word2]
  simp only [tensor2, Function.comp, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
  simp [Equiv.swap_apply_left, Equiv.swap_apply_right]

lemma trace_mul_self_nonneg {X : Op a} (hX : X.IsHermitian) : 0 ≤ (X * X).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_nonneg (fun p _ => Finset.sum_nonneg (fun q _ => ?_))
  have h : X q p = star (X p q) := by
    have := congrFun (congrFun hX q) p
    rw [← this]; rfl
  rw [h, show star (X p q) = conj (X p q) from rfl, Complex.mul_conj]
  exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _)

lemma trace_mul_conj_herm {O X : Op a} (hO : O.IsHermitian) (hX : X.IsHermitian) :
    conj ((O * X).trace) = (O * X).trace := by
  have h := Matrix.trace_conjTranspose (O * X)
  rw [Matrix.conjTranspose_mul, hO.eq, hX.eq, Matrix.trace_mul_comm] at h
  exact h.symm

lemma sq_nonneg_of_conj_eq {z : ℂ} (hz : conj z = z) : 0 ≤ z * z := by
  have h := Complex.mul_conj z
  rw [hz] at h
  rw [h]
  exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _)

/-- Trace of `M` against a cone element is the weighted sum of the traces against generators. -/
lemma trace_mul_cone (M : Op (Word a 2)) {N : ℕ} (w : Fin N → ℝ) (X : Fin N → Op a) :
    (M * ∑ k, (w k : ℂ) • tensor2 (X k) (X k)).trace =
      ∑ k, (w k : ℂ) * (M * tensor2 (X k) (X k)).trace := by
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

lemma cone_nonneg {N : ℕ} (w : Fin N → ℝ) (t : Fin N → ℂ) (hw : ∀ k, 0 ≤ w k)
    (ht : ∀ k, 0 ≤ t k) : 0 ≤ ∑ k, (w k : ℂ) * t k :=
  Finset.sum_nonneg (fun k _ => mul_nonneg (Complex.zero_le_real.mpr (hw k)) (ht k))

end SoSAux

open SoSAux in
theorem solution (d : ℕ) (L : Op (Word (Fin d) 2)) (hL : L ∈ SoS (Fin d)) :
    0 ≤ (swapOp (Fin d) * L).trace ∧
    (∀ O : Op (Fin d), O.IsHermitian → 0 ≤ (tensor2 O O * L).trace) ∧
    (∀ O₁ O₂ : Op (Fin d), O₁.IsHermitian → O₂.IsHermitian →
      (tensor2 O₁ O₂ * L).trace = (tensor2 O₂ O₁ * L).trace) ∧
    (∀ Q : Op (Fin d), 0 ≤ (tensor2 Qᴴ Q * L).trace) := by
  obtain ⟨N, w, X, hwX, rfl⟩ := hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [trace_mul_cone]
    refine cone_nonneg w _ (fun k => (hwX k).1) (fun k => ?_)
    rw [trace_swap_tensor2]
    exact trace_mul_self_nonneg (hwX k).2
  · intro O hO
    rw [trace_mul_cone]
    refine cone_nonneg w _ (fun k => (hwX k).1) (fun k => ?_)
    rw [trace_tensor2_mul]
    exact sq_nonneg_of_conj_eq (trace_mul_conj_herm hO (hwX k).2)
  · intro O₁ O₂ _ _
    rw [trace_mul_cone, trace_mul_cone]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [trace_tensor2_mul, trace_tensor2_mul, mul_comm ((O₁ * X k).trace)]
  · intro Q
    rw [trace_mul_cone]
    refine cone_nonneg w _ (fun k => (hwX k).1) (fun k => ?_)
    rw [trace_tensor2_mul]
    have hX := (hwX k).2
    have h1 : (Qᴴ * X k).trace = conj ((Q * X k).trace) := by
      have h := Matrix.trace_conjTranspose (X k * Q)
      rw [Matrix.conjTranspose_mul, hX.eq, Matrix.trace_mul_comm (X k) Q] at h
      exact h
    rw [h1, mul_comm, Complex.mul_conj]
    exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _)

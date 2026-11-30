-- Prove2me | solution 1 for PINNNeuralTangent.param_gradients_small
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:08:42.621163+00:00
-- url     : https://prove2.me/submissions/82698912-1697-431a-bdc2-d2acde4d2e60

import Mathlib
import Definitions.hex_80.hex_08.Def_PINNNeuralTangent_Basic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff

namespace PINNNeuralTangent

theorem _root_.solution (σ : ℝ → ℝ) (hσ : ActivationBounded4 σ)
    {Nb Nr : ℕ} (a b : ℝ) (xb : Fin Nb → ℝ) (xr : Fin Nr → ℝ) (hdata : IsModelData a b xb xr)
    (g f : ℝ → ℝ) (T : ℝ) (hT : 0 < T) (θ : (N : ℕ) → ℝ → PIdx N → ℝ)
    (hflow : ∀ N, IsGradFlow (modelLoss σ xb xr g f) (θ N) T)
    (h1 : ParamsUnifBounded T θ)
    (h2 : ResidualSumBound σ xb xr g f T θ) :
    ∃ (C : ℝ) (N₀ : ℕ), ∀ N ≥ N₀, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc a b, ∀ k : Fin N,
      |pd (fun θ' => netU σ θ' x) (θ N t) (idxW0 k)| ≤ C / Real.sqrt N ∧
      |pd (fun θ' => netU σ θ' x) (θ N t) (idxW1 k)| ≤ C / Real.sqrt N ∧
      |pd (fun θ' => netU σ θ' x) (θ N t) (idxB0 k)| ≤ C / Real.sqrt N ∧
      |pd (fun θ' => netUxx σ θ' x) (θ N t) (idxW0 k)| ≤ C / Real.sqrt N ∧
      |pd (fun θ' => netUxx σ θ' x) (θ N t) (idxW1 k)| ≤ C / Real.sqrt N ∧
      |pd (fun θ' => netUxx σ θ' x) (θ N t) (idxB0 k)| ≤ C / Real.sqrt N := by
  classical
  obtain ⟨hs, S, hS, bs⟩ := hσ
  obtain ⟨B, hB, bθ⟩ := h1
  have ds (k : ℕ) (z : ℝ) : HasDerivAt (iteratedDeriv k σ) (iteratedDeriv (k+1) σ z) z := by
    rw [iteratedDeriv_succ]
    exact (hs.differentiable_iteratedDeriv k (ENat.natCast_lt_of_coe_top_le_withTop le_rfl k) z).hasDerivAt
  have chain (k : ℕ) (w b y : ℝ) : HasDerivAt
      (fun z => iteratedDeriv k σ (w*z+b)) (iteratedDeriv (k+1) σ (w*y+b)*w) y := by
    simpa [Function.comp_def] using (ds k (w*y+b)).comp y
      (((hasDerivAt_id y).const_mul w).add_const b)
  have xx {N : ℕ} (q : PIdx N → ℝ) (x : ℝ) : netUxx σ q x =
      (1/Real.sqrt N) * ∑ j, q (idxW1 j) * (iteratedDeriv 2 σ (q (idxW0 j)*x+q (idxB0 j))*q (idxW0 j))*q (idxW0 j) := by
    have d1 : deriv (fun y => netU σ q y) = fun y =>
        (1/Real.sqrt N) * ∑ j, q (idxW1 j) * (iteratedDeriv 1 σ (q (idxW0 j)*y+q (idxB0 j))*q (idxW0 j)) := by
      funext y
      simpa [netU] using (((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
        (chain 0 (q (idxW0 j)) (q (idxB0 j)) y).const_mul (q (idxW1 j)))).const_mul
          (1/Real.sqrt N)).add_const (q idxB1)).deriv
    rw [netUxx, d1]
    convert ((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      (((chain 1 (q (idxW0 j)) (q (idxB0 j)) x).mul_const (q (idxW0 j))).const_mul
        (q (idxW1 j))))).const_mul (1/Real.sqrt N)).deriv using 1 <;>
      simp only [mul_assoc]
  let X := |a| + |b| + 1
  refine ⟨S*(1+B)^3*(1+X)*4, 1, ?_⟩
  intro N hN t ht x hx k
  let q := θ N t
  have bx : |x| ≤ X := by
    dsimp [X]
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
  have coord (p j : PIdx N) : HasDerivAt (fun s => Function.update q p s j)
      (if j = p then 1 else 0) (q p) := by
    by_cases h : j = p
    · subst j
      simpa using hasDerivAt_id' (q p)
    · simpa [Function.update_of_ne h, h] using hasDerivAt_const (q p) (q j)
  have form (p : PIdx N) := fun (j : Fin N) =>
    (coord p (idxW1 j)).mul ((ds 0 _).comp (q p)
      (((coord p (idxW0 j)).mul_const x).add (coord p (idxB0 j))))
  have form2 (p : PIdx N) := fun (j : Fin N) =>
    (((coord p (idxW1 j)).mul (((ds 2 _).comp (q p)
      (((coord p (idxW0 j)).mul_const x).add (coord p (idxB0 j)))).mul
      (coord p (idxW0 j)))).mul (coord p (idxW0 j)))
  have D (p : PIdx N) := (((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => form p j)).const_mul
    (1/Real.sqrt N)).add (coord p idxB1)).deriv
  have E (p : PIdx N) := ((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => form2 p j)).const_mul
    (1/Real.sqrt N)).deriv
  have bq (p) : |q p| ≤ B := bθ N t ht p
  have bs0 (z) : |σ z| ≤ S := by simpa using bs 0 (by decide) z
  have bs1 (z) : |deriv σ z| ≤ S := by simpa using bs 1 (by decide) z
  have bX : 0 ≤ X := (abs_nonneg x).trans bx
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  repeat' apply And.intro
  · have H := D (idxW0 k)
    unfold pd netU
    rw [show θ N t = q from rfl]
    refine le_trans (le_of_eq (congrArg abs H)) ?_
    rw [Finset.sum_eq_single k]
    · simp [idxW0, idxW1, idxB0, idxB1, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [div_eq_inv_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans (b := B*(S*X))
      · first
        | exact bs0 _
        | gcongr <;> first | apply bq | exact bx | apply bs1 | exact bs _ (by decide) _
      · apply sub_nonneg.mp
        ring_nf
        positivity
    · intro j _ hj
      simp [idxW0, idxW1, idxB0, idxB1, hj, Ne.symm hj]
    · simp
  · have H := D (idxW1 k)
    unfold pd netU
    rw [show θ N t = q from rfl]
    refine le_trans (le_of_eq (congrArg abs H)) ?_
    rw [Finset.sum_eq_single k]
    · simp [idxW0, idxW1, idxB0, idxB1, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [div_eq_inv_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans (b := S)
      · first
        | exact bs0 _
        | gcongr <;> first | apply bq | exact bx | apply bs1 | exact bs _ (by decide) _
      · apply sub_nonneg.mp
        ring_nf
        positivity
    · intro j _ hj
      simp [idxW0, idxW1, idxB0, idxB1, hj, Ne.symm hj]
    · simp
  · have H := D (idxB0 k)
    unfold pd netU
    rw [show θ N t = q from rfl]
    refine le_trans (le_of_eq (congrArg abs H)) ?_
    rw [Finset.sum_eq_single k]
    · simp [idxW0, idxW1, idxB0, idxB1, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [div_eq_inv_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans (b := B*S)
      · first
        | exact bs0 _
        | gcongr <;> first | apply bq | exact bx | apply bs1 | exact bs _ (by decide) _
      · apply sub_nonneg.mp
        ring_nf
        positivity
    · intro j _ hj
      simp [idxW0, idxW1, idxB0, idxB1, hj, Ne.symm hj]
    · simp
  · have H := E (idxW0 k)
    simp_rw [xx]
    unfold pd
    rw [show θ N t = q from rfl]
    refine le_trans (le_of_eq (congrArg abs H)) ?_
    rw [Finset.sum_eq_single k]
    · simp [idxW0, idxW1, idxB0, idxB1, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [div_eq_inv_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans (b := (B*(S*X*B+S))*B+B*(S*B))
      · grw [abs_add_le]
        simp only [abs_mul]
        grw [abs_add_le]
        simp only [abs_mul]
        first
        | exact bs0 _
        | gcongr <;> first | apply bq | exact bx | apply bs1 | exact bs _ (by decide) _
      · apply sub_nonneg.mp
        ring_nf
        positivity
    · intro j _ hj
      simp [idxW0, idxW1, idxB0, idxB1, hj, Ne.symm hj]
    · simp
  · have H := E (idxW1 k)
    simp_rw [xx]
    unfold pd
    rw [show θ N t = q from rfl]
    refine le_trans (le_of_eq (congrArg abs H)) ?_
    rw [Finset.sum_eq_single k]
    · simp [idxW0, idxW1, idxB0, idxB1, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [div_eq_inv_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans (b := S*B*B)
      · first
        | exact bs0 _
        | gcongr <;> first | apply bq | exact bx | apply bs1 | exact bs _ (by decide) _
      · apply sub_nonneg.mp
        ring_nf
        positivity
    · intro j _ hj
      simp [idxW0, idxW1, idxB0, idxB1, hj, Ne.symm hj]
    · simp
  · have H := E (idxB0 k)
    simp_rw [xx]
    unfold pd
    rw [show θ N t = q from rfl]
    refine le_trans (le_of_eq (congrArg abs H)) ?_
    rw [Finset.sum_eq_single k]
    · simp [idxW0, idxW1, idxB0, idxB1, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [div_eq_inv_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans (b := B*(S*B)*B)
      · first
        | exact bs0 _
        | gcongr <;> first | apply bq | exact bx | apply bs1 | exact bs _ (by decide) _
      · apply sub_nonneg.mp
        ring_nf
        positivity
    · intro j _ hj
      simp [idxW0, idxW1, idxB0, idxB1, hj, Ne.symm hj]
    · simp

end PINNNeuralTangent

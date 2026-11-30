-- Prove2me | solution 1 for IDPDilation.dilation_eq_scaled_rhs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:45:13.962163+00:00
-- url     : https://prove2.me/submissions/d5f9013d-0e36-49e0-9862-53f70f4f704c

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

open scoped Pointwise

open FourBlockIP.FPT

theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (M : ℕ) (hM : 0 < M)
    (b : Fin m → ℤ) :
    (M : ℝ) • {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (A i j : ℝ) * x j) = castVec b} =
    {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (A i j : ℝ) * x j) = castVec ((M : ℤ) • b)} := by
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  ext x
  constructor
  · rintro ⟨y, ⟨hy0, hyA⟩, rfl⟩
    refine ⟨fun j => ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (Nat.cast_nonneg M) (hy0 j)
    · funext i
      have := congrFun hyA i
      simp only [castVec, Pi.smul_apply, smul_eq_mul] at this ⊢
      push_cast at this ⊢
      rw [← this, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
  · rintro ⟨hx0, hxA⟩
    refine ⟨(1 / (M : ℝ)) • x, ⟨fun j => ?_, ?_⟩, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) (hx0 j)
    · funext i
      have := congrFun hxA i
      simp only [castVec, Pi.smul_apply, smul_eq_mul] at this ⊢
      push_cast at this ⊢
      have h2 : ∑ j, (A i j : ℝ) * (1 / (M : ℝ) * x j) =
          (1 / (M : ℝ)) * ∑ j, (A i j : ℝ) * x j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
      rw [h2, this]
      field_simp
    · show (M : ℝ) • ((1 / (M : ℝ)) • x) = x
      rw [smul_smul, mul_one_div_cancel hMr, one_smul]

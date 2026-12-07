-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_gaussian_lattice_tail
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T19:19:15.820432+00:00
-- url     : https://prove2.me/submissions/28c5d1ef-2ac5-4705-9d02-005f6154cf7d

import Mathlib
set_option autoImplicit false

theorem solution {A R h c : ℝ} (hA : 0 ≤ A) (hR : 0 < R) (hh : 0 < h) (hc : 0 < c)
    (u : ℕ → ℂ) (hu : ∀ j, ‖u j‖ ≤ A*Real.exp (-c*(R+(j:ℝ)*h)^2)) :
    Summable u ∧
      (∑' j, ‖u j‖) ≤ A*Real.exp (-c*R^2)/(1-Real.exp (-2*c*R*h)) := by
  let r := Real.exp (-2*c*R*h)
  let C := A*Real.exp (-c*R^2)
  have hr₀ : 0 ≤ r := Real.exp_nonneg _
  have hr₁ : r < 1 := by
    apply Real.exp_lt_one_iff.mpr
    have H : 0 < 2*c*R*h := by positivity
    linarith
  have H (j : ℕ) : ‖u j‖ ≤ C*r^j := by
    refine (hu j).trans ?_
    have he : -c*(R+(j:ℝ)*h)^2 ≤ -c*R^2 + (j:ℝ)*(-2*c*R*h) := by
      nlinarith [mul_nonneg hc.le (sq_nonneg ((j:ℝ)*h))]
    calc
      _ ≤ A*Real.exp (-c*R^2 + (j:ℝ)*(-2*c*R*h)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hA
      _ = C*r^j := by
        dsimp [C,r]
        rw [Real.exp_add,Real.exp_nat_mul]
        ring
  have hsum : Summable (fun j : ℕ => C*r^j) := (summable_geometric_of_lt_one hr₀ hr₁).mul_left C
  have hn : Summable (fun j => ‖u j‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) H hsum
  refine ⟨hn.of_norm,?_⟩
  calc
    _ ≤ ∑' j, C*r^j := hn.tsum_le_tsum H hsum
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr₁]; rfl

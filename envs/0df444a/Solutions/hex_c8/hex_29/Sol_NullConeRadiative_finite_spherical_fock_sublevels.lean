-- Prove2me | solution 1 for NullConeRadiative.finite_spherical_fock_sublevels
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T01:41:32.957673+00:00
-- url     : https://prove2.me/submissions/6ff88fcb-a341-48f8-a902-9032785f9ee9

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Prod
import Mathlib.Tactic
import Theorems.hex_a0.hex_bf.Thm_NullConeOccupation_finite_cost_sublevel

theorem solution (s : ℝ) (hs : 0 < s) :
    let Mode := (j : ℕ) × (ℕ × Fin (2*(j+2)+1) × Fin 2)
    let freq := fun (i : Mode) =>
      Real.sqrt (((i.2.1 : ℝ)+1)^2 + ((i.1 : ℝ)+1)*((i.1 : ℝ)+4)) / s
    ∀ E : ℝ, Finite {n : Mode →₀ ℕ // n.sum (fun i k => (k : ℝ) * freq i) ≤ E} := by
  intro Mode freq E
  have components (i : Mode) :
      (i.2.1 : ℝ) + 1 ≤ freq i * s ∧ (i.1 : ℝ) + 1 ≤ freq i * s := by
    dsimp [freq]
    rw [div_mul_cancel₀ _ hs.ne']
    constructor <;> apply Real.le_sqrt_of_sq_le
    · nlinarith [mul_nonneg (show 0 ≤ (i.1 : ℝ)+1 by positivity)
                     (show 0 ≤ (i.1 : ℝ)+4 by positivity)]
    · nlinarith [sq_nonneg ((i.2.1 : ℝ)+1), Nat.cast_nonneg (α := ℝ) i.1]
  have floor (i : Mode) : 1/s ≤ freq i := by
    apply (div_le_iff₀ hs).mpr
    linarith [(components i).1, Nat.cast_nonneg (α := ℝ) i.2.1]
  apply NullConeOccupation.finite_cost_sublevel freq E (1/s) (by positivity) floor
  let B := ⌊E*s⌋₊
  let Labels := (j : Fin (B+1)) × (Fin (B+1) × Fin (2*(j.val+2)+1) × Fin 2)
  have bounds (x : {i : Mode // freq i ≤ E}) : x.val.1 ≤ B ∧ x.val.2.1 ≤ B := by
    have h := mul_le_mul_of_nonneg_right x.property hs.le
    obtain ⟨hk,hj⟩ := components x.val
    exact ⟨Nat.le_floor (by linarith), Nat.le_floor (by linarith)⟩
  let encode (x : {i : Mode // freq i ≤ E}) : Labels :=
    ⟨⟨x.val.1,Nat.lt_succ_of_le (bounds x).1⟩,
      ⟨x.val.2.1,Nat.lt_succ_of_le (bounds x).2⟩, x.val.2.2⟩
  let decode (x : Labels) : Mode := ⟨x.1.val,x.2.1.val,x.2.2⟩
  apply Finite.of_injective encode
  intro x y h
  exact Subtype.ext (congrArg decode h)

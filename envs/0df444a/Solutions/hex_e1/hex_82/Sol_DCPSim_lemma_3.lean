-- Prove2me | solution 1 for DCPSim.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:35.797139+00:00
-- url     : https://prove2.me/submissions/f39277a3-8b36-4d16-9d38-902c51aeeea8

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab

open DCPSim

private theorem diag_of_mem {n : ℕ} {u : (Mat n)ˣ} (hu : u ∈ DiagUnits n) :
    (u : Mat n).IsDiag := by
  unfold DiagUnits at hu
  induction hu using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact Matrix.isDiag_one
  | mul x y _ _ hx hy =>
    rw [Units.val_mul, ← hx.diagonal_diag, ← hy.diagonal_diag, Matrix.diagonal_mul_diagonal]
    exact Matrix.isDiag_diagonal _
  | inv x _ hx =>
    have hinv : (x : Mat n)⁻¹ = (↑(x⁻¹) : Mat n) := Matrix.inv_eq_left_inv x.inv_mul
    rw [← hinv, ← hx.diagonal_diag, Matrix.inv_diagonal]
    exact Matrix.isDiag_diagonal _

theorem solution {n : ℕ} (G : Subgroup (Mat n)ˣ) (hG : G ≤ DCPGroup n) (ψ : Bits n → ℂ)
    (hψ : ψ ∈ FixG G) :
    supp ψ ⊆ SigmaDelta G := by
  intro v hv δ hδ
  change ψ v ≠ 0 at hv
  have hd := diag_of_mem (n := n) (u := δ) hδ.2
  have hfix : (δ : Mat n).mulVec ψ = ψ := hψ (δ : Mat n) ⟨δ, hδ.1, rfl⟩
  have heq := congrFun hfix v
  rw [← hd.diagonal_diag, Matrix.mulVec_diagonal] at heq
  have hone : (δ : Mat n).diag v = 1 := by
    apply mul_right_cancel₀ hv
    rw [heq, one_mul]
  rw [← hd.diagonal_diag, ket, Matrix.diagonal_mulVec_single, hone, one_mul]

-- Prove2me | solution 1 for InfoDisturbance.Uniform.trace_unitary_le
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:02:48.303885+00:00
-- url     : https://prove2.me/submissions/dcf8ddef-4360-4abb-b30c-1f16b8a24d68

import Definitions.hex_e1.hex_24.Def_InfoDisturbance_Uniform_Model
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open scoped Matrix ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator
open QAlgorithms QAlgorithms.QuditFidelity MeasureTheory

namespace Aux
theorem tu {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.PosSemidef)
    (V W : Matrix (Fin d) (Fin d) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) (hWX : W * X = cfc Real.sqrt (Xᴴ * X)) :
    ‖(V * X).trace‖ ≤ ‖(W * X).trace‖ := by
  have XH : Xᴴ = X := hX.1.eq
  have X0 : 0 ≤ X := Matrix.nonneg_iff_posSemidef.2 hX
  have hs : cfc Real.sqrt (Xᴴ * X) = X := by
    have h0 : 0 ≤ X * X := by
      have := Matrix.posSemidef_conjTranspose_mul_self X
      rw [XH] at this
      exact Matrix.nonneg_iff_posSemidef.2 this
    rw [XH, ← cfcₙ_eq_cfc, ← CFC.sqrt_eq_real_sqrt (X * X) h0, CFC.sqrt_mul_self X X0]
  rw [hWX, hs]
  have hH := hX.1
  set U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hU
  have Uu : U ∈ Matrix.unitaryGroup (Fin d) ℂ := hH.eigenvectorUnitary.2
  set ev := hH.eigenvalues with hev
  have ev0 : ∀ i, 0 ≤ ev i := fun i => hX.eigenvalues_nonneg i
  have spec : X = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have UhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 Uu
  have tr : ∀ A : Matrix (Fin d) (Fin d) ℂ, (A * X).trace = ∑ i, (Uᴴ * A * U) i i * (ev i : ℂ) := by
    intro A
    conv_lhs => rw [spec]
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    have : Uᴴ * (A * (U * Matrix.diagonal (fun i => (ev i : ℂ)))) = (Uᴴ * A * U) * Matrix.diagonal (fun i => (ev i : ℂ)) := by
      simp only [Matrix.mul_assoc]
    rw [this]
    unfold Matrix.trace
    simp only [Matrix.diag_apply, Matrix.mul_diagonal]
  have trX : X.trace = ∑ i, (ev i : ℂ) := by
    have h := tr 1
    rw [Matrix.one_mul] at h
    rw [h, Matrix.mul_one, UhU]
    simp
  have Bu : Uᴴ * V * U ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    have h1 : Uᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Unitary.star_mem Uu
    exact mul_mem (mul_mem h1 hV) Uu
  have R : ‖X.trace‖ = ∑ i, ev i := by
    rw [trX, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg (fun i _ => ev0 i))]
  rw [R, tr V]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ev0 i)]
  exact mul_le_of_le_one_left (ev0 i) (entry_norm_bound_of_unitary Bu i i)
end Aux
end

open scoped Matrix ComplexOrder Kronecker
open QAlgorithms QAlgorithms.QuditFidelity MeasureTheory
namespace InfoDisturbance.Uniform

theorem _root_.solution {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.PosSemidef)
    (V W : Matrix (Fin d) (Fin d) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) (hWX : W * X = cfc Real.sqrt (Xᴴ * X)) :
    ‖(V * X).trace‖ ≤ ‖(W * X).trace‖  := by
  exact Aux.tu X hX V W hV hW hWX


end InfoDisturbance.Uniform


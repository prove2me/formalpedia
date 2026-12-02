-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.continuous_phase_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:28:26.057884+00:00
-- url     : https://prove2.me/submissions/ce523846-7f2f-4e8e-90b5-65be5e88f9dd

module
public import Definitions.hex_35.hex_68.Def_UnitaryProducts_PaperProof_SpinRemainders
public import Definitions.hex_2f.hex_d3.Def_UnitaryProducts_PaperProof_SpinUniform
public import Theorems.hex_d7.hex_03.Thm_UnitaryProducts_PaperProof_Spin_phase_defect_rationalized


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter Asymptotics Complex Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution {ω : ℝ} (hω : 0 < ω) (θ : ℝ) {T : ℕ} (hT : 0 < T) :
    (T : ℝ) * |Real.sqrt (ω ^ 2 * (T : ℝ) ^ 2 + θ ^ 2) / 2 - ω * T / 2| ≤
      θ ^ 2 / (2 * ω) := by
  have ht : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have he : (T : ℝ) * |Real.sqrt (ω ^ 2 * (T : ℝ) ^ 2 + θ ^ 2) / 2 - ω * T / 2| =
      |(T : ℝ) * (Real.sqrt (ω ^ 2 * (T : ℝ) ^ 2 + θ ^ 2) / 2 - ω * T / 2)| := by
    rw [abs_mul, abs_of_pos ht]
  rw [he, phase_defect_rationalized hω ht,
    abs_of_nonneg (by positivity : 0 ≤ θ ^ 2 / (2 * (Real.sqrt (ω ^ 2 + (θ / T) ^ 2) + ω)))]
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  linarith [Real.sqrt_nonneg (ω ^ 2 + (θ / T) ^ 2)]
end UnitaryProducts.PaperProof.Spin

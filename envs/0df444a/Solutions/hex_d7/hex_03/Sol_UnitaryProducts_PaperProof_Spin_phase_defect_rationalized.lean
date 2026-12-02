-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.phase_defect_rationalized
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:47:10.204153+00:00
-- url     : https://prove2.me/submissions/86c9dd17-d771-4f1c-a17a-4c36d3fcfaba

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (θ : ℝ) :
    t * (Real.sqrt (a ^ 2 * t ^ 2 + θ ^ 2) / 2 - a * t / 2) =
      θ ^ 2 / (2 * (Real.sqrt (a ^ 2 + (θ / t) ^ 2) + a)) := by
  have hinside : a ^ 2 * t ^ 2 + θ ^ 2 = t ^ 2 * (a ^ 2 + (θ / t) ^ 2) := by
    field_simp
  have hroot : Real.sqrt (a ^ 2 * t ^ 2 + θ ^ 2) =
      t * Real.sqrt (a ^ 2 + (θ / t) ^ 2) := by
    rw [hinside, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs, abs_of_pos ht]
  have hden : Real.sqrt (a ^ 2 + (θ / t) ^ 2) + a ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) ha)
  have hs := Real.sq_sqrt (add_nonneg (sq_nonneg a) (sq_nonneg (θ / t)))
  rw [hroot]
  apply (eq_div_iff (mul_ne_zero (by norm_num) hden)).mpr
  field_simp at hs ⊢
  linear_combination hs
end UnitaryProducts.PaperProof.Spin

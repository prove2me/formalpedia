-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.spin_distance_matrix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:21:47.194464+00:00
-- url     : https://prove2.me/submissions/ce9e5e2e-fd1d-4b0c-a2ff-553fe60c56d1

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_a9.hex_94.Thm_UnitaryProducts_PaperProof_Spin_evol_involution
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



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
theorem _root_.solution {d : ℕ} [NeZero d]
    {N M : Matrix (Fin d) (Fin d) ℂ}
    (hN : N.IsHermitian) (hM : M.IsHermitian)
    (hNN : N * N = 1) (hMM : M * M = 1)
    (φ : ℝ) (hNM : N * M + M * N = (2 * Real.cos φ : ℂ) • 1)
    (a b : ℝ) :
    star (evol N a - evol M b) * (evol N a - evol M b) =
      ((2 - 2 * Real.cos a * Real.cos b -
        2 * Real.sin a * Real.sin b * Real.cos φ : ℝ) : ℂ) • 1 := by
  have hn : star N = N := hN
  have hm : star M = M := hM
  rw [evol_involution hN hNN, evol_involution hM hMM]
  simp only [star_sub, star_smul, star_one, hn, hm, Complex.star_def,
    map_mul, Complex.conj_I, Complex.conj_ofReal, mul_sub, sub_mul,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hNN, hMM]
  have ha : (Real.cos a : ℂ) ^ 2 + (Real.sin a : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq a
  have hb : (Real.cos b : ℂ) ^ 2 + (Real.sin b : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq b
  push_cast
  ext i j
  have hnm := congrArg (fun A : Matrix (Fin d) (Fin d) ℂ ↦ A i j) hNM
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hnm ⊢
  ring_nf
  simp only [Complex.I_sq]
  simp only [Complex.ofReal_cos, Complex.ofReal_sin] at ha hb hnm
  linear_combination (1 : Matrix (Fin d) (Fin d) ℂ) i j * ha +
    (1 : Matrix (Fin d) (Fin d) ℂ) i j * hb -
    (Complex.sin (a : ℂ) * Complex.sin (b : ℂ)) * hnm
end UnitaryProducts.PaperProof.Spin

-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.odd_error_geometric
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:30:18.4859+00:00
-- url     : https://prove2.me/submissions/1aa380b5-5547-4008-b56a-5a6175012bdf

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_36.hex_17.Thm_UnitaryProducts_PaperProof_Spin_xz_imaginary_norm
public import Theorems.hex_da.hex_9e.Thm_UnitaryProducts_PaperProof_Spin_half_turn_step_scalar
public import Theorems.hex_64.hex_69.Thm_UnitaryProducts_PaperProof_Spin_odd_step_power
public import Theorems.hex_68.hex_40.Thm_UnitaryProducts_PaperProof_Spin_odd_frozen_rotation_factor
public import Theorems.hex_f0.hex_98.Thm_UnitaryProducts_PaperProof_Spin_odd_frozen_rotation
public import Theorems.hex_b5.hex_76.Thm_UnitaryProducts_PaperProof_Spin_odd_error_powered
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
theorem _root_.solution (θ : ℝ) (k : ℕ) :
    let T : ℕ := 2 * k + 1
    let ζ := Real.sqrt (π ^ 2 * (T : ℝ) ^ 2 + θ ^ 2) / 2 - π * T / 2
    let α := θ / (2 * T)
    let β := Real.arctan (θ / (π * T))
    let A := xz (Real.cos α) (-Real.sin α) -
      (Real.cos ζ : ℂ) • xz (Real.cos β) (-Real.sin β)
    ‖frameError π θ T‖ = ‖A + (I * Real.sin ζ) • 1‖ ∧
      ‖frameError π θ T‖ = Real.sqrt (‖A‖ ^ 2 + Real.sin ζ ^ 2) := by
  intro T ζ α β A
  let N := xz (Real.cos α) (-Real.sin α)
  let M := xz (Real.cos β) (-Real.sin β)
  have hN : ((-I) • N) ^ T = (-I) ^ T • N := by
    simpa only [half_turn_step_scalar] using odd_step_power α k
  have hM : ((-I) • M) ^ T = (-I) ^ T • M := by
    simpa only [half_turn_step_scalar] using odd_step_power β k
  have hresidual : (-I) ^ T • (M * evol M ζ) =
      (-I) ^ T • ((Real.cos ζ : ℂ) • M - (I * Real.sin ζ) • 1) := by
    have hrotation := odd_frozen_rotation β ζ k
    rw [odd_frozen_rotation_factor] at hrotation
    exact hrotation
  have hsecond : ((-I) • N) ^ T - ((-I) • M) ^ T * evol M ζ =
      (-I) ^ T • (A + (I * Real.sin ζ) • 1) := by
    rw [hN, hM, smul_mul_assoc, hresidual]
    dsimp [N, M, A]
    simp only [smul_add, smul_sub]
    abel
  have hn : ‖frameError π θ T‖ = ‖A + (I * Real.sin ζ) • 1‖ := by
    calc
      ‖frameError π θ T‖ = ‖((-I) • N) ^ T - ((-I) • M) ^ T * evol M ζ‖ :=
        odd_error_powered θ k
      _ = ‖A + (I * Real.sin ζ) • 1‖ := by
        rw [hsecond, norm_smul, norm_pow]
        simp
  refine ⟨hn, hn.trans ?_⟩
  have ha : A = xz (Real.cos α - Real.cos ζ * Real.cos β)
      (-Real.sin α + Real.cos ζ * Real.sin β) := by
    ext i j
    simp [A, xz, Complex.real_smul]
    ring
  rw [ha, xz_imaginary_norm]
end UnitaryProducts.PaperProof.Spin

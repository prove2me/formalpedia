-- Prove2me | solution 1 for UnitaryProducts.PaperProof.diagonal_crossing_witness
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:44:28.720814+00:00
-- url     : https://prove2.me/submissions/62aabc37-2b8a-42c2-b193-9a98cca6c421

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_b2.hex_62.Def_UnitaryProducts_PaperProof_Crossings
public import Theorems.hex_81.hex_9c.Thm_UnitaryProducts_Separation_isHermitian_real_smul
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology
open Set Real Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution :
    let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
    let H : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun s ↦ (s - 1 / 2) • Matrix.diagonal ![1, -1]
    Continuous H ∧ Continuous (fun _ : ℝ ↦ P) ∧ IsStarProjection P ∧
      (∀ s, (H s).IsHermitian ∧ Commute (H s) P ∧
        H s * P = (s - 1 / 2) • P ∧
        H s * (1 - P) = -(s - 1 / 2) • (1 - P)) ∧ H (1 / 2) = 0 := by
  intro P H
  have hdiag : (Matrix.diagonal ![(1 : ℂ), -1]).IsHermitian := by
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    change star ![(1 : ℂ), -1] = ![1, -1]
    ext i
    fin_cases i <;> simp
  have hP : IsStarProjection P := by
    constructor
    · change P * P = P
      simp [P, Matrix.diagonal_mul_diagonal]
    · change star P = P
      simp [P, Matrix.star_eq_conjTranspose]
  refine ⟨(continuous_id.sub continuous_const).smul continuous_const,
    continuous_const, hP, ?_, ?_⟩
  · intro s
    refine ⟨UnitaryProducts.Separation.isHermitian_real_smul hdiag _, ?_, ?_, ?_⟩
    all_goals ext i j; fin_cases i <;> fin_cases j <;>
      simp [H, P, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul]
  · simp [H]
end UnitaryProducts.PaperProof

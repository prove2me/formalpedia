-- Prove2me | solution 1 for UnitaryProducts.PaperProof.gap_coefficients_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:36:37.760922+00:00
-- url     : https://prove2.me/submissions/e5212054-3471-464d-91cd-0167bbba6055

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_9c.hex_25.Def_UnitaryProducts_PaperProof_GapAdapted
public import Theorems.hex_4c.hex_16.Thm_UnitaryProducts_Corrector_frameBound_nonneg
public import Theorems.hex_ab.hex_46.Thm_UnitaryProducts_Corrector_frameLip_nonneg
public import Theorems.hex_32.hex_c2.Thm_UnitaryProducts_PaperProof_cellConstant_eq_frameBound
public import Theorems.hex_4c.hex_7f.Thm_UnitaryProducts_Paper_UnitStepsProse_center_bound_nonneg
public import Theorems.hex_af.hex_2d.Thm_UnitaryProducts_Paper_paperFrameMult_deriv_eq_series
public import Theorems.hex_b0.hex_23.Thm_UnitaryProducts_Paper_paperFrameMult_eq_series


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Real Set Matrix MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin (d + 1)) (𝕜 := ℂ)
namespace UnitaryProducts.PaperProof
theorem _root_.solution :
    0 ≤ cellConstant 2 ∧ 0 ≤ frameMult 2 ∧
    0 ≤ cellConstant 2 / 4 + 1 / 64 + 2 * deriv frameMult 2 := by
  have hw : (2 : ℝ) < 2 * π := by linarith [pi_gt_three]
  have hc : 0 ≤ cellConstant 2 := by
    rw [cellConstant_eq_frameBound (by norm_num) hw]
    exact UnitaryProducts.Paper.UnitStepsProse.center_bound_nonneg (by norm_num) hw
  have hN : 0 ≤ frameMult 2 := by
    rw [paperFrameMult_eq_series (by norm_num) hw]
    exact frameBound_nonneg (by norm_num)
  have hd : 0 ≤ deriv frameMult 2 := by
    rw [paperFrameMult_deriv_eq_series (by norm_num) hw]
    exact frameLip_nonneg (by norm_num)
  exact ⟨hc, hN, by positivity⟩
end UnitaryProducts.PaperProof

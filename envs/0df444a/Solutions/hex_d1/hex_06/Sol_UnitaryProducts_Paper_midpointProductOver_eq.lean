-- Prove2me | solution 1 for UnitaryProducts.Paper.midpointProductOver_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:53:57.631087+00:00
-- url     : https://prove2.me/submissions/99a2ae38-5fe8-44c2-a6fb-db96bfe17c36

module
public import Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Theorems.hex_b0.hex_38.Thm_UnitaryProducts_Paper_pieceProduct_congr_evol
public import Theorems.hex_8f.hex_df.Thm_UnitaryProducts_Paper_evol_smul_eq
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal Pointwise
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts.Paper
theorem _root_.solution (A : ℝ → 𝕄) (T : ℝ) (n : ℕ) (s : ℕ → ℝ) :
    midpointProductOver A T n s = UnitaryProducts.pieceProduct
      (UnitaryProducts.scheduleDuration (fun j ↦ T * s j) n)
      (fun j ↦ A ((s j + s (j + 1)) / 2)) n := by
  unfold midpointProductOver midpointProduct UnitaryProducts.heldProduct
  refine pieceProduct_congr_evol (fun j ↦ ?_) n
  simp only [id, UnitaryProducts.scheduleDuration, evol_smul_eq]
  split_ifs <;> simp [mul_sub]
end UnitaryProducts.Paper

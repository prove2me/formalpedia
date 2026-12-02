-- Prove2me | solution 1 for UnitaryProducts.PaperProof.unitSupNorm_shift_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:12:30.802411+00:00
-- url     : https://prove2.me/submissions/e451d7e8-e735-4f4c-a4a5-13bb8c7b2a96

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Theorems.hex_08.hex_96.Thm_UnitaryProducts_PaperProof_exists_norm_eq_unitSupNorm
public import Theorems.hex_d5.hex_0e.Thm_UnitaryProducts_Paper_norm_le_unitSupNorm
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
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] {D : ℝ → 𝕄}
    (hD : ContinuousOn D (Icc (0 : ℝ) 1)) :
    LipschitzWith 1 (fun b : ℝ ↦ unitSupNorm (fun s ↦ D s - b • (1 : 𝕄))) := by
  have hmax (b : ℝ) := exists_norm_eq_unitSupNorm
    (hD.sub (continuousOn_const (c := b • (1 : 𝕄))))
  have hle (a b : ℝ) :
      unitSupNorm (fun s ↦ D s - a • (1 : 𝕄)) ≤
        unitSupNorm (fun s ↦ D s - b • (1 : 𝕄)) + |a - b| := by
    obtain ⟨s, hs, he⟩ := hmax a
    change ‖D s - a • (1 : 𝕄)‖ = unitSupNorm (fun s ↦ D s - a • (1 : 𝕄)) at he
    rw [← he]
    calc
      _ ≤ ‖D s - b • (1 : 𝕄)‖ + ‖(b - a) • (1 : 𝕄)‖ := by
        convert norm_add_le (D s - b • (1 : 𝕄)) ((b - a) • (1 : 𝕄)) using 1
        simp [sub_smul, sub_add_sub_cancel]
      _ ≤ _ := by
        have hnb : ‖D s - b • (1 : 𝕄)‖ ≤ unitSupNorm (fun s ↦ D s - b • (1 : 𝕄)) :=
          norm_le_unitSupNorm (hD.sub continuousOn_const) hs
        simpa [norm_smul, abs_sub_comm] using add_le_add_right hnb |a - b|
  apply LipschitzWith.of_le_add
  simpa only [Real.dist_eq] using hle
end UnitaryProducts.PaperProof

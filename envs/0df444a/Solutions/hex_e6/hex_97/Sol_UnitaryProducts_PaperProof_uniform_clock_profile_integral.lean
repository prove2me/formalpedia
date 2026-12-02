-- Prove2me | solution 1 for UnitaryProducts.PaperProof.uniform_clock_profile_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:05:19.255181+00:00
-- url     : https://prove2.me/submissions/8d5f4bfd-6a34-470b-a22e-aa6305a72b77

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_83.hex_cd.Def_UnitaryProducts_PaperProof_UniformCellGeometry
public import Definitions.hex_d2.hex_4b.Def_UnitaryProducts_PaperProof_UniformCellIntegrals
public import Definitions.hex_ba.hex_0f.Def_UnitaryProducts_Prose_ResidualPointwise
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_03.hex_1d.Def_UnitaryProducts_PaperProof_UniformCells
public import Theorems.hex_ec.hex_37.Thm_UnitaryProducts_PaperProof_clock_profile_cell_split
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
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
attribute [local instance] UnitaryProducts.PaperProof.uniformMeasurableSpace
attribute [local instance] UnitaryProducts.PaperProof.uniformBorelSpace
namespace UnitaryProducts.PaperProof
theorem _root_.solution {N : ℕ} (hN : 0 < N) {f : ℝ → ℝ}
    (hf : Continuous f) :
    IntervalIntegrable (fun s ↦ f ((N : ℝ) * s - clock (N * s))) volume 0 1 ∧
    (∫ s in (0 : ℝ)..1, f ((N : ℝ) * s - clock (N * s))) =
      ∫ u in (-(1/2) : ℝ)..(1/2), f u := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hcells := clock_profile_cell_split N hf
  have hi := hcells.1.comp_mul_left (c := (N : ℝ))
  simp only [zero_div, div_self hn] at hi
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_comp_mul_left
    (fun t ↦ f (t - clock t)) hn]
  simp only [mul_zero, mul_one, smul_eq_mul]
  rw [hcells.2.2]
  field_simp
end UnitaryProducts.PaperProof

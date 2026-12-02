-- Prove2me | solution 1 for UnitaryProducts.PaperProof.uniform_local_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:34:13.07145+00:00
-- url     : https://prove2.me/submissions/9da1bc96-d786-413d-9fa0-34650a3f8cca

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
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_f7.hex_5c.Thm_UnitaryProducts_norm_sub_le_of_derivWithin_le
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
theorem _root_.solution {T : ℝ} (hT : 0 ≤ T) {N : ℕ}
    (H Hd : ℝ → 𝕄)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    {L M : ℝ} (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ L)
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Hd t - Hd s‖ ≤ M * |t - s|)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ‖H b-H a‖ ≤ L*|b-a| ∧
    ‖(T/N) • H b-(T/N) • H a‖ ≤ (T/(N:ℝ)^2)*L*|(N:ℝ)*(b-a)| ∧
    ‖(T/(N:ℝ)^2) • Hd b-(T/(N:ℝ)^2) • Hd a‖ ≤
      (T/(N:ℝ)^3)*M*|(N:ℝ)*(b-a)| := by
  have hh := norm_sub_le_of_derivWithin_le hd hbd a ha b hb
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using hh
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨hh, ?_, ?_⟩ <;>
    rw [← smul_sub, norm_smul_of_nonneg (by positivity), abs_mul, abs_of_pos hn]
  · refine (mul_le_mul_of_nonneg_left hh (div_nonneg hT hn.le)).trans_eq
      (by field_simp [hn.ne'])
  · refine (mul_le_mul_of_nonneg_left (hl a ha b hb) (div_nonneg hT (sq_nonneg _))).trans_eq
      (by field_simp [hn.ne'])
end UnitaryProducts.PaperProof

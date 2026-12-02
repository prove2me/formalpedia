-- Prove2me | solution 1 for UnitaryProducts.Prose.isGreatest_spectralTop
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:28:12.897371+00:00
-- url     : https://prove2.me/submissions/8d8fe82c-5b5d-4be5-844e-bc1c236838a8

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_04.hex_4f.Thm_UnitaryProducts_isLeast_spectralBottom
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {A : 𝕄} (hA : A.IsHermitian) :
    IsGreatest (spectrum ℝ A) (-spectralBottom (-A)) := by
  have hl := isLeast_spectralBottom hA.neg
  have hm : -spectralBottom (-A) ∈ spectrum ℝ A := by
    have := hl.1
    rw [← spectrum.neg_eq] at this
    simpa using this
  refine ⟨hm, fun x hx ↦ ?_⟩
  have hx' : -x ∈ spectrum ℝ (-A) := by
    rw [← spectrum.neg_eq]
    simpa using hx
  have := hl.2 hx'
  linarith
end UnitaryProducts.Prose

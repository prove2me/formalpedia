-- Prove2me | solution 1 for UnitaryProducts.PaperProof.arctan_antiderivative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:08:38.794088+00:00
-- url     : https://prove2.me/submissions/8a6a1a7b-050b-4f3e-83a0-c54d0dc0bcfe

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Theorems.hex_a3.hex_07.Thm_UnitaryProducts_PaperProof_radius_pos
public import Theorems.hex_a9.hex_ba.Thm_UnitaryProducts_Prose_chord_arctan_antiderivative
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
open Real Set MeasureTheory
open UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution {w : ℝ} (hw0 : 0 < w) (hw : w < 2 * π) (v : ℝ) :
    HasDerivAt (fun v : ℝ ↦ Real.arctan (v * Real.tan (w / 4)) / Real.sin (w / 2))
      (1 / (2 * radius w v)) v := by
  have h := (chord_arctan_antiderivative hw0 hw v).div_const 2
  have hsin : Real.sin (w / 2) = 2 * Real.sin (w / 4) * Real.cos (w / 4) := by
    rw [show w / 2 = 2 * (w / 4) by ring, Real.sin_two_mul]
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · dsimp only
    rw [hsin]
    ring
  · have hrp := radius_pos hw0.le hw v
    have hden : cos (w / 4) ^ 2 + sin (w / 4) ^ 2 * v ^ 2 = radius w v := by
      simp only [radius]; ring
    rw [hden]
    field_simp [hrp.ne']
end UnitaryProducts.PaperProof

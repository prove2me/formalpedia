-- Prove2me | solution 1 for UnitaryProducts.PaperProof.canonical_cell_curve
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:06:09.597351+00:00
-- url     : https://prove2.me/submissions/fe423a17-e491-475f-bb0a-20986a593757

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Definitions.hex_c8.hex_1e.Def_UnitaryProducts_PaperProof_UniformDerivativeSeries
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Theorems.hex_43.hex_27.Thm_UnitaryProducts_PaperProof_self_frame_series_curve
public import Theorems.hex_b5.hex_28.Thm_UnitaryProducts_Paper_hasWidth_iff
public import Theorems.hex_af.hex_2d.Thm_UnitaryProducts_Paper_paperFrameMult_deriv_eq_series
public import Theorems.hex_b0.hex_23.Thm_UnitaryProducts_Paper_paperFrameMult_eq_series
public import Theorems.hex_5e.hex_61.Thm_UnitaryProducts_Paper_paperFrameOp_eq_series


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {Ω : ℝ → 𝕄} {w : ℝ}
    (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hΩ : IsTimeDepHamiltonian Ω)
    (hwidth : HasWidth Ω w)
    (hcΩ : ContDiffOn ℝ 2 Ω (Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ 1 (fun s ↦ paperFrameOp (Ω s) (derivWithin Ω (Icc (0 : ℝ) 1) s))
      (Icc (0 : ℝ) 1) ∧
    ∀ s ∈ Icc (0 : ℝ) 1,
      (‖derivWithin (fun t ↦ paperFrameOp (Ω t) (derivWithin Ω (Icc (0 : ℝ) 1) t))
        (Icc (0 : ℝ) 1) s‖ ≤
        frameMult w * ‖derivWithin (derivWithin Ω (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) s‖ +
          2 * deriv frameMult w * ‖derivWithin Ω (Icc (0 : ℝ) 1) s‖ ^ 2) ∧
      (‖derivWithin (fun t ↦ paperFrameOp (Ω t) (derivWithin Ω (Icc (0 : ℝ) 1) t))
        (Icc (0 : ℝ) 1) s‖ ≤
        frameMult w * ‖derivWithin (derivWithin Ω (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) s‖ +
          2 * deriv frameMult w * ‖derivWithin (fun t ↦ evol (Ω t) 1) (Icc (0 : ℝ) 1) s‖ *
            ‖derivWithin Ω (Icc (0 : ℝ) 1) s‖ +
          (frameMult w - frameMult 0) * ‖derivWithin Ω (Icc (0 : ℝ) 1) s‖ ^ 2) := by
  have hwidth := (hasWidth_iff hΩ).1 hwidth
  let K := Icc (0 : ℝ) 1
  have heq : EqOn (fun s ↦ paperFrameOp (Ω s) (derivWithin Ω K s))
      (fun s ↦ frameOp (Ω s) (derivWithin Ω K s)) K := by
    intro s hs
    exact paperFrameOp_eq_series (hΩ s hs) hw (hwidth s hs) _
  have hseries := self_frame_series_curve hw0 hw hΩ hwidth hcΩ
  have hder (s : ℝ) (hs : s ∈ K) := derivWithin_congr heq (heq hs)
  refine ⟨hseries.1.congr heq, ?_⟩
  intro s hs
  rw [hder s hs, paperFrameMult_eq_series hw0 hw,
    paperFrameMult_deriv_eq_series hw0 hw,
    paperFrameMult_eq_series (le_refl 0) (by positivity)]
  exact hseries.2 s hs
end UnitaryProducts.PaperProof

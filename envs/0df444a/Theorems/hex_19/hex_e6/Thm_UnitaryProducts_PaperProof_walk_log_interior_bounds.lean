-- Prove2me | Theorems.hex_19.hex_e6.Thm_UnitaryProducts_PaperProof_walk_log_interior_bounds
-- name    : UnitaryProducts.PaperProof.walk_log_interior_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:42:53.615719+00:00
-- url     : https://prove2.me/theorems/19e6b731-aa31-599e-9542-bd396fcf8b57
-- title:
--   Paper Proof: walk log interior bounds
-- statement:
--   Freeze the scalar center, localize the principal branch, and undo the phase.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkLog.lean#L448-L493
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkLog.lean#L448-L493

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.walk_log_interior_bounds
    {H Hd Hdd W Wd Wdd : ℝ → 𝕄}
   {w s c : ℝ}
   (hw : w < 2 * π)
   (hs : s ∈ Ioo (0 : ℝ) 1)
    (hH : ∀ x ∈ Icc (0 : ℝ) 1, (H x).IsHermitian)
   (hc : ContinuousOn H (Icc (0 : ℝ) 1))
    (hcenter : ‖H s - (c : ℂ) • 1‖ ≤ w / 2)
   (he : ∀ x ∈ Icc (0 : ℝ) 1, evol (H x) 1 = W x)
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt H (Hd x) x)
   (hdd : HasDerivAt Hd (Hdd s) s)
    (hW : ContinuousOn W (Icc (0 : ℝ) 1))
   (hWd : ContinuousOn Wd (Icc (0 : ℝ) 1))
    (hWdd : ContinuousOn Wdd (Icc (0 : ℝ) 1))
   (hdW : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt W (Wd x) x)
    (hddW : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt Wd (Wdd x) x) :
    ‖Hd s‖ ≤ walkLogSlope w * ‖Wd s‖ ∧
      ‖Hdd s‖ ≤ walkLogSlope w * ‖Wdd s‖ + (Real.cos (w/4))⁻¹^2*‖Wd s‖^2 := by sorry

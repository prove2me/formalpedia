-- Prove2me | Theorems.hex_46.hex_54.Thm_UnitaryProducts_PaperProof_centered_resolvent_le
-- name    : UnitaryProducts.PaperProof.centered_resolvent_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:42:52.193441+00:00
-- url     : https://prove2.me/theorems/4654ee18-d8cf-5d82-a26d-c74b365bde18
-- title:
--   Paper Proof: centered resolvent le
-- statement:
--   The resolvent bound `‖Z_u‖ ≤ 1/r_u` of the proof of Lemma A.2, at a centered point
--   `e^{-iH}` with `‖H‖ ≤ w/2`: normality gives the spectral maximum, and on the phase interval
--   the squared chord decreases with the absolute angle, as in the display.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkLog.lean#L287-L341
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkLog.lean#L287-L341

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

theorem UnitaryProducts.PaperProof.centered_resolvent_le {H : 𝕄} (hH : H.IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hHs : ‖H‖ ≤ w / 2) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ‖walkLogResolvent (evol H 1) u‖ ≤
      (Real.sqrt (1 - 2 * u * (1 - u) * (1 - Real.cos (w / 2))))⁻¹ := by sorry

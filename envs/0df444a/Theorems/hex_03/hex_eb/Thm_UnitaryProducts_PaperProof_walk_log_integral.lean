-- Prove2me | Theorems.hex_03.hex_eb.Thm_UnitaryProducts_PaperProof_walk_log_integral
-- name    : UnitaryProducts.PaperProof.walk_log_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:42:40.719738+00:00
-- url     : https://prove2.me/theorems/03ebb42e-aa2b-5b82-bd89-3f6d7ba78f71
-- title:
--   Paper Proof: walk log integral
-- statement:
--   Lemma A.2: the shifted integral formula for `H`, verified by the
--   principal-turn eigenvalue calculation in `centered_integral`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkLog.lean#L223-L237
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkLog.lean#L223-L237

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

theorem UnitaryProducts.PaperProof.walk_log_integral {H W : 𝕄} (μ : ℝ)
    (hH : (H - (μ : ℂ) • 1).IsHermitian)
    (hn : ‖H - (μ : ℂ) • 1‖ < π)
    (he : evol H 1 = W)
    (hcut : spectrum ℂ (evol (H - (μ : ℂ) • 1) 1) ⊆ Complex.slitPlane) :
    H = (μ : ℂ) • 1 + I •
      (∫ u : ℝ in (0 : ℝ)..1,
        (Complex.exp (I * (μ : ℂ)) • W - 1) *
          walkLogResolvent (Complex.exp (I * (μ : ℂ)) • W) u) := by sorry

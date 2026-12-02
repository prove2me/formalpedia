-- Prove2me | Theorems.hex_36.hex_97.Thm_UnitaryProducts_PaperProof_jump_sample_slope
-- name    : UnitaryProducts.PaperProof.jump_sample_slope
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:15:29.498996+00:00
-- url     : https://prove2.me/theorems/3697fec0-6ef2-5238-92db-bd78e426687a
-- title:
--   Paper Proof: jump sample slope
-- statement:
--   On an actual mesh cell, the slope is `T` times the derivative integral;
--   the two endpoint errors are `h/(2T)` and its norm is at most `L`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/AffineJumps.lean#L144-L173
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/AffineJumps.lean#L144-L173

module
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
public import Definitions.hex_4d.hex_bf.Def_UnitaryProducts_PaperProof_AffineJumps
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "J" => Icc (0 : ℝ) 1
set_option maxHeartbeats 800000

theorem UnitaryProducts.PaperProof.jump_sample_slope {H Hd : ℝ → 𝕄} {T : ℕ} (hT : 0 < T)
    (hd : ∀ s ∈ J, HasDerivWithinAt H (Hd s) J s)
    {h L : ℝ} (hlip : ∀ s ∈ J, ∀ t ∈ J, ‖Hd t - Hd s‖ ≤ h * |t - s|)
    (hbd : ∀ s ∈ J, ‖Hd s‖ ≤ L) {j : ℕ} (hj : j < T) :
    let a := (j : ℝ) / T
    let b := ((j : ℝ) + 1) / T
    let D := (T : ℝ) • (H b - H a)
    D = (T : ℝ) • (∫ s in a..b, Hd s) ∧
      ‖Hd b - D‖ ≤ h / (2 * T) ∧ ‖D - Hd a‖ ≤ h / (2 * T) ∧ ‖D‖ ≤ L := by sorry

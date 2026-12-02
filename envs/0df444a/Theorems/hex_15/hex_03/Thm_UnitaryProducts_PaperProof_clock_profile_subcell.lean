-- Prove2me | Theorems.hex_15.hex_03.Thm_UnitaryProducts_PaperProof_clock_profile_subcell
-- name    : UnitaryProducts.PaperProof.clock_profile_subcell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:06.892332+00:00
-- url     : https://prove2.me/theorems/1503c75c-0459-51d3-bfca-9c7a64f36ec4
-- title:
--   Paper Proof: clock profile subcell
-- statement:
--   Translate a continuous profile on any part of a rounded cell by `u = t-j`.
--   The rounding ties are null sets, so no evenness assumption is needed.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCellIntegrals.lean#L29-L45
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCellIntegrals.lean#L29-L45

module
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_d2.hex_4b.Def_UnitaryProducts_PaperProof_UniformCellIntegrals
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set MeasureTheory
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.clock_profile_subcell (j : ℤ) {f : ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ} (hab : a ≤ b) (ha : -(1 / 2 : ℝ) ≤ a) (hb : b ≤ 1 / 2) :
    IntervalIntegrable (fun t ↦ f (t - clock t)) volume (j + a) (j + b) ∧
    (∫ t in (j + a)..(j + b), f (t - clock t)) = ∫ u in a..b, f u := by sorry

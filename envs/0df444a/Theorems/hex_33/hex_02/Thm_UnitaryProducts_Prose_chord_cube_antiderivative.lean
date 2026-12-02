-- Prove2me | Theorems.hex_33.hex_02.Thm_UnitaryProducts_Prose_chord_cube_antiderivative
-- name    : UnitaryProducts.Prose.chord_cube_antiderivative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:32:24.756023+00:00
-- url     : https://prove2.me/theorems/33029cea-2672-5ce7-8840-d77c0b6ff664
-- title:
--   Prose: chord cube antiderivative
-- statement:
--   Auxiliary antiderivative for the second standard integral in Lemma A.2: `v/(cos²(w/4) r)`
--   has derivative `r⁻³`, with `r²=cos²(w/4)+sin²(w/4)v²`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ChainSteps.lean#L129-L151
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ChainSteps.lean#L129-L151

module
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
set_option autoImplicit true
@[expose] public section
public section
open Real Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose

theorem UnitaryProducts.Prose.chord_cube_antiderivative {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (v : ℝ) :
    HasDerivAt
      (fun v : ℝ ↦ v / (Real.cos (w / 4) ^ 2 *
        Real.sqrt (Real.cos (w / 4) ^ 2 + Real.sin (w / 4) ^ 2 * v ^ 2)))
      (1 / Real.sqrt (Real.cos (w / 4) ^ 2 + Real.sin (w / 4) ^ 2 * v ^ 2) ^ 3) v := by sorry

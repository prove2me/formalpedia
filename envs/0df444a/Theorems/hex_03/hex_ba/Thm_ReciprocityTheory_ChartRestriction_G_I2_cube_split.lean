-- Prove2me | Theorems.hex_03.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_I2_cube_split
-- name    : ReciprocityTheory.ChartRestriction.G.I2.cube_split
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T12:28:13.819178+00:00
-- url     : https://prove2.me/theorems/03ba1644-3354-503a-bce6-d9986821358f
-- title:
--   I2: cube split
-- statement:
--   The I2 construction uses the cube split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/CubeSplit.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/CubeSplit.lean#L9-L22

import Definitions.hex_07.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PointNormSqNonnegQuotient
import Definitions.hex_2a.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CubeSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField MeasureTheory Col
noncomputable section

theorem ReciprocityTheory.ChartRestriction.G.I2.cube_split {α β : Type} [Fintype α] [Fintype β] (f : (α ⊕ β → ℝ) → ENNReal)
    (hf : Measurable f) :
    ∫⁻ x in cubeIco (α ⊕ β), f x =
      ∫⁻ y in cubeIco β, ∫⁻ t in cubeIco α, f (fun k => Sum.elim t y k) := by sorry

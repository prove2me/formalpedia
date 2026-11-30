-- Prove2me | Theorems.hex_23.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_I2_ChA_span_act
-- name    : ReciprocityTheory.ChartRestriction.G.I2.ChA.span_act
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:04:25.580312+00:00
-- url     : https://prove2.me/theorems/23de6590-7bf7-4dbe-9d3e-54f63d51ce6e
-- title:
--   Ch A: span act
-- statement:
--   The Ch A construction uses the span act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/PrjMemOfSpan.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/PrjMemOfSpan.lean#L86-L88

import Definitions.hex_16.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ActOmegaExpand
import Definitions.hex_b0.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PrjMemOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ChA

theorem ReciprocityTheory.ChartRestriction.G.I2.ChA.span_act {dim : (E →+* ℂ) → ℕ} (S : Set (Vsp dim))
    (hS : ∀ (α : 𝓞 E) y, y ∈ S → act α y ∈ S) (α : 𝓞 E) {a : Vsp dim}
    (ha : a ∈ Submodule.span ℝ S) : act α a ∈ Submodule.span ℝ S := by sorry

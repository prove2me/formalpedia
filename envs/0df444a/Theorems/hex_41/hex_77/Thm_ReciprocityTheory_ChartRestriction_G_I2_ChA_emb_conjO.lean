-- Prove2me | Theorems.hex_41.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_I2_ChA_emb_conjO
-- name    : ReciprocityTheory.ChartRestriction.G.I2.ChA.emb_conjO
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:14:13.795976+00:00
-- url     : https://prove2.me/theorems/41771a3f-aa4e-57f8-8b73-d8a99370bb71
-- title:
--   Ch A: emb conj O
-- statement:
--   The Ch A construction uses the emb conj O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/NormProjectionSq.lean#L115-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/NormProjectionSq.lean#L115-L118

import Definitions.hex_1f.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_HfRsmulRight
import Definitions.hex_78.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_NormProjectionSq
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

theorem ReciprocityTheory.ChartRestriction.G.I2.ChA.emb_conjO [IsCMField E] (α : 𝓞 E) (τ : E →+* ℂ) :
    τ ((conjO α : 𝓞 E) : E) = (starRingEnd ℂ) (τ (α : E)) := by sorry

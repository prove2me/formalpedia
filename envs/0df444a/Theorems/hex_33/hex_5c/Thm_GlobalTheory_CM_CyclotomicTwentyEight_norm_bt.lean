-- Prove2me | Theorems.hex_33.hex_5c.Thm_GlobalTheory_CM_CyclotomicTwentyEight_norm_bt
-- name    : GlobalTheory.CM.CyclotomicTwentyEight.norm_bt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:17:50.428114+00:00
-- url     : https://prove2.me/theorems/335cdf1c-bdd7-454e-b264-21741441c432
-- title:
--   Cyclotomic Twenty Eight: norm bt
-- statement:
--   The Cyclotomic Twenty Eight construction uses the norm bt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/CMLattices/IsCyclotomicExtensionCyclotomicField28.lean#L205-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/CMLattices/IsCyclotomicExtensionCyclotomicField28.lean#L205-L209

import Mathlib
import Definitions.hex_57.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PrincipalRootReZeroImSq
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_76.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsCyclotomicExtensionCyclotomicField28
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Polynomial
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.CM
open GlobalTheory.CM.CyclotomicTwentyEight

theorem GlobalTheory.CM.CyclotomicTwentyEight.norm_bt : bt * IsCMField.ringOfIntegersComplexConj CyclotomicFieldTwentyEight bt * host.rt = (-z + z ^ 3 - z ^ 9) * dd := by sorry

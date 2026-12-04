-- Prove2me | Theorems.hex_1b.hex_c2.Thm_CompanionTheory_Zuck_zuckT_thrS
-- name    : CompanionTheory.Zuck.zuckT_thrS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T17:26:24.648829+00:00
-- url     : https://prove2.me/theorems/1bc2ec34-0c59-53bb-8c79-4b52f08685ec
-- title:
--   Zuck: zuck T thr S
-- statement:
--   The Zuck construction uses the zuck T thr S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ZuckermanCommutation/ZuckermanFunctors/ZuckDualTThrS.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ZuckermanCommutation/ZuckermanFunctors/ZuckDualTThrS.lean#L6-L9

import Definitions.hex_41.hex_c9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_FormalDegreeConstantDiscrete
import Definitions.hex_0a.hex_93.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_ZuckDualTOfZuckDual
import Definitions.hex_c6.hex_c1.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_ZuckDualTThrS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.Zuck

theorem CompanionTheory.Zuck.zuckT_thrS : CompanionTheory.LimBd.Main.ZuckT fun _ ε => ReciprocityTheory.ChartRestriction.DS.G2.thrS ε := by sorry

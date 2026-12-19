-- Prove2me | Theorems.hex_31.hex_21.Thm_CrystallineSemistableComparison_cstSmooth_of_side
-- name    : CrystallineSemistableComparison.cstSmooth_of_side
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T05:52:31.566426+00:00
-- url     : https://prove2.me/theorems/31214af9-0a6b-5fb3-9bbf-c0976861d097
-- title:
--   Crystalline Semistable Comparison: cst Smooth of side
-- statement:
--   The Crystalline Semistable Comparison construction uses the cst Smooth of side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/CstSmooth2.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/CstSmooth2.lean#L14-L14

import Mathlib
import Definitions.hex_4f.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CstSmoothOfP
import Definitions.hex_eb.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SumCoord
import Definitions.hex_96.hex_4b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicCyclicCup_LAdicPassageNarrowDuality
import Definitions.hex_0b.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CstSmooth2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison

theorem CrystallineSemistableComparison.cstSmooth_of_side (h : EtSideS) : CstSmooth := by sorry

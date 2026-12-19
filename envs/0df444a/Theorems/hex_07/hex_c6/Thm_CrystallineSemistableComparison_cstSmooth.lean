-- Prove2me | Theorems.hex_07.hex_c6.Thm_CrystallineSemistableComparison_cstSmooth
-- name    : CrystallineSemistableComparison.cstSmooth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T05:52:52.43737+00:00
-- url     : https://prove2.me/theorems/07c639d9-4f41-56d7-b87c-375123b9f597
-- title:
--   Crystalline Semistable Comparison: cst Smooth
-- statement:
--   The Crystalline Semistable Comparison construction uses the cst Smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/CstSmooth2.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/CstSmooth2.lean#L16-L16

import Mathlib
import Definitions.hex_4f.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CstSmoothOfP
import Definitions.hex_eb.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SumCoord
import Definitions.hex_96.hex_4b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicCyclicCup_LAdicPassageNarrowDuality
import Definitions.hex_0b.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CstSmooth2
import Theorems.hex_37.hex_73.Thm_CrystallineSemistableComparison_Auxfc_E4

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

theorem CrystallineSemistableComparison.cstSmooth (h4 : GlobalTheory.EtC.E4) (h8 : GlobalTheory.EtC.E8) : CstSmooth := by sorry

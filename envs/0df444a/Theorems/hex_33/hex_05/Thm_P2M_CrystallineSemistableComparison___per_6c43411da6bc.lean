-- Prove2me | Theorems.hex_33.hex_05.Thm_P2M_CrystallineSemistableComparison___per_6c43411da6bc
-- name    : P2M_CrystallineSemistableComparison___per_6c43411da6bc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:04:06.226837+00:00
-- url     : https://prove2.me/theorems/33052e39-67e7-5753-a238-84de894527f6
-- title:
--   P2 M Crystalline Semistable Comparison   per 6c43411da6bc: P2 M Crystalline Semistable Comparison   per 6c43411da6bc
-- statement:
--   The P2 M Crystalline Semistable Comparison   per 6c43411da6bc construction uses the P2 M Crystalline Semistable Comparison   per 6c43411da6bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/TranscendentalPeriodUnits/IsUOfIsUnit.lean#L15-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/TranscendentalPeriodUnits/IsUOfIsUnit.lean#L15-L15

import Mathlib
import Definitions.hex_a8.hex_0c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BcrisRegularPeriodRing
import Definitions.hex_47.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_FixedBaseSurjectivity_Imports
import Definitions.hex_0c.hex_f3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_IsUOfIsUnit
import Theorems.hex_07.hex_7e.Thm_P2M_Formalism_BasicNotions_CmpTie_Compat__D_7a1f5880eda7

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
open Formalism.Per6 GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem P2M_CrystallineSemistableComparison___per_6c43411da6bc (g : K.fixingSubgroup) (x : BdR l) : (per l K).σ g x = σD g.1 x := by sorry

alias «CrystallineSemistableComparison».«σ_per» := P2M_CrystallineSemistableComparison___per_6c43411da6bc

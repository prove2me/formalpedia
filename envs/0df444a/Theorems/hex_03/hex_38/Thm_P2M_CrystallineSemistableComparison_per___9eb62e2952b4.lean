-- Prove2me | Theorems.hex_03.hex_38.Thm_P2M_CrystallineSemistableComparison_per___9eb62e2952b4
-- name    : P2M_CrystallineSemistableComparison_per___9eb62e2952b4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:32:06.95048+00:00
-- url     : https://prove2.me/theorems/0338135f-1185-5e56-ae6b-21019edab65c
-- title:
--   P2 M Crystalline Semistable Comparison per   9eb62e2952b4: P2 M Crystalline Semistable Comparison per   9eb62e2952b4
-- statement:
--   The P2 M Crystalline Semistable Comparison per   9eb62e2952b4 construction uses the P2 M Crystalline Semistable Comparison per   9eb62e2952b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/TranscendentalPeriodUnits/CrystallineSemistableComparison.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/TranscendentalPeriodUnits/CrystallineSemistableComparison.lean#L16-L16

import Mathlib
import Definitions.hex_f5.hex_d3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_CrBase
import Definitions.hex_c0.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_CrystallineSemistableComparison
import Theorems.hex_87.hex_9b.Thm_GroundTheory_PAdicHodge_untilt_frobeniusEquiv_symm_epsilon_ne_one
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
local notation "ιB" => ACris.iotaB (untilt_epsilon (p := l)) untilt_frobeniusEquiv_symm_epsilon_ne_one

theorem P2M_CrystallineSemistableComparison_per___9eb62e2952b4 (g : K.fixingSubgroup) (x : BdR l) : (per l K).σ g x = σD g.1 x := by sorry

alias «CrystallineSemistableComparison».«per_σ» := P2M_CrystallineSemistableComparison_per___9eb62e2952b4

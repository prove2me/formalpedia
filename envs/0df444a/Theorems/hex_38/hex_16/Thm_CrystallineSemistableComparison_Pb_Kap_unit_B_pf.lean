-- Prove2me | Theorems.hex_38.hex_16.Thm_CrystallineSemistableComparison_Pb_Kap_unit_B_pf
-- name    : CrystallineSemistableComparison.Pb.Kap.unit_B_pf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:21:35.545216+00:00
-- url     : https://prove2.me/theorems/3816d428-a5eb-5d01-8968-bc700466ae3b
-- title:
--   Kap: unit B pf
-- statement:
--   The Kap construction uses the unit B pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/ValuationChainProofs/unitB.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/ValuationChainProofs/unitB.lean#L16-L22

import Definitions.hex_58.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ChainOf
import Definitions.hex_6d.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_unitB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {R : Per l K} {m : ℕ}

theorem CrystallineSemistableComparison.Pb.Kap.unit_B_pf {L : Lev R m} (hL : L.Good) : IsUnit ((l : L.B)) := by sorry

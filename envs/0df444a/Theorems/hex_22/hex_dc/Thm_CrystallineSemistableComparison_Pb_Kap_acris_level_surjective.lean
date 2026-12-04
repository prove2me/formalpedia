-- Prove2me | Theorems.hex_22.hex_dc.Thm_CrystallineSemistableComparison_Pb_Kap_acris_level_surjective
-- name    : CrystallineSemistableComparison.Pb.Kap.acris_level_surjective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:14:09.085904+00:00
-- url     : https://prove2.me/theorems/22dca293-b44f-5e70-9dc8-46105bf07f1a
-- title:
--   Kap: acris level surjective
-- statement:
--   The Kap construction uses the acris level surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/ValuationChainProofs/RHofTrSurj.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/ValuationChainProofs/RHofTrSurj.lean#L44-L48

import Mathlib
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Definitions.hex_40.hex_a6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_RHofTrSurj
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
open GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
variable {l : ℕ} [Fact l.Prime]

theorem CrystallineSemistableComparison.Pb.Kap.acris_level_surjective (n : ℕ) : Function.Surjective ((PAlg.base l).cris n) := by sorry

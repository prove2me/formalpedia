-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CrisLog.logEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:11:56.393423+00:00
-- url     : https://prove2.me/submissions/b253c273-1810-4d20-b4a7-1109ad5bdcae

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_14.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLogUnique
import Theorems.hex_c5.hex_9a.Thm_GlobalTheory_CompanionTheory_CrisLog_isLog_exists
import Theorems.hex_cb.hex_6b.Thm_GlobalTheory_CompanionTheory_CrisLog_isLog_unique
import Theorems.hex_48.hex_06.Thm_GlobalTheory_CompanionTheory_CrisLog_isLog_local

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
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CrisLog
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.CrisLog
theorem _root_.solution : CrystallineSemistableComparison.E.LogEx := fun l _ A n =>
  ⟨isLog_exists A n, fun w y y' => isLog_unique A n w y y', fun e w w' y y' => isLog_local A n e w w' y y'⟩
end GlobalTheory.CompanionTheory.CrisLog

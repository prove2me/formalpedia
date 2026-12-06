-- Prove2me | solution 2 for GlobalTheory.T.truncated_witt_isNoetherian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:37:02.929838+00:00
-- url     : https://prove2.me/submissions/1943db10-56ec-4fa1-91c9-1d14371af1a3

import Mathlib
import Definitions.hex_34.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedWittIsNoetherian
import Definitions.hex_9d.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ResCoeff
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_2a.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedWittIsNoetherianStatement
import Theorems.hex_99.hex_98.Thm_GlobalTheory_CompanionTheory_WittLevel_isNoetherianRing_Wm_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {k : Type} [Field k] [CharP k l] [PerfectRing k l], IsNoetherianRing (Wc.Wm l k 1) := by
  first | exact @GlobalTheory.CompanionTheory.WittLevel.isNoetherianRing_Wm_one | exact GlobalTheory.CompanionTheory.WittLevel.isNoetherianRing_Wm_one | (intros; apply GlobalTheory.CompanionTheory.WittLevel.isNoetherianRing_Wm_one <;> assumption)
end _root_.GlobalTheory.T

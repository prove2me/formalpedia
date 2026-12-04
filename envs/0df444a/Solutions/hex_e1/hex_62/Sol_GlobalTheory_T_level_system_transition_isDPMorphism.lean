-- Prove2me | solution 1 for GlobalTheory.T.level_system_transition_isDPMorphism
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:51:21.780488+00:00
-- url     : https://prove2.me/submissions/c79013ac-62cf-4eb1-8b93-88494df1886f

import Mathlib
import Definitions.hex_50.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelSystemTransitionIsDPMorphism
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_a8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelSystemTransitionIsDPMorphismStatement
import Theorems.hex_94.hex_15.Thm_GlobalTheory_CompanionTheory_LatC_levSys_ddp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ} (h : LevHyp l K M), ∀ m, IsDPMorphism ((levSys h).L (m + 1)).γ ((levSys h).L m).γ ((levSys h).dA m) := by
  first | exact @GlobalTheory.CompanionTheory.LatC.levSys_ddp | exact GlobalTheory.CompanionTheory.LatC.levSys_ddp | (intros; apply GlobalTheory.CompanionTheory.LatC.levSys_ddp <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | Theorems.hex_02.hex_1a.Thm_GlobalTheory_CompanionTheory_LatC_gP_kP
-- name    : GlobalTheory.CompanionTheory.LatC.gP_kP
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:21:17.316362+00:00
-- url     : https://prove2.me/theorems/021a56e6-aafb-5757-b226-e1b5d92a02d0
-- title:
--   Lat C: g P k P
-- statement:
--   The Lat C construction uses the g P k P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelGaloisFixesIntegers.lean#L6-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelGaloisFixesIntegers.lean#L6-L12

import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_b4.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelGaloisFixesIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatC

theorem GlobalTheory.CompanionTheory.LatC.gP_kP {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
    (g : K.fixingSubgroup) (x : K) : gP l g (kP l K x) = kP l K x := by sorry

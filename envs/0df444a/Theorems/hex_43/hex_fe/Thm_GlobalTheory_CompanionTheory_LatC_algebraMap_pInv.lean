-- Prove2me | Theorems.hex_43.hex_fe.Thm_GlobalTheory_CompanionTheory_LatC_algebraMap_pInv
-- name    : GlobalTheory.CompanionTheory.LatC.algebraMap_pInv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:20:58.295165+00:00
-- url     : https://prove2.me/theorems/43fe1507-ce8a-511d-a86c-4c272ec4c1ab
-- title:
--   Lat C: algebra Map p Inv
-- statement:
--   The Lat C construction uses the algebra Map p Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelIotaLamEqToB.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelIotaLamEqToB.lean#L13-L17

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_0a.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelIotaLamEqToB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatC

theorem GlobalTheory.CompanionTheory.LatC.algebraMap_pInv {l : ℕ} [Fact l.Prime] (z : ↥(algebraMap (BdRp l) (BdR l)).range) :
    algebraMap (BdRp l) (BdR l) (pInv l z) = z.1 := by sorry

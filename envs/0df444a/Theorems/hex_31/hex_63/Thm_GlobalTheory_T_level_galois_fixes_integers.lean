-- Prove2me | Theorems.hex_31.hex_63.Thm_GlobalTheory_T_level_galois_fixes_integers
-- name    : GlobalTheory.T.level_galois_fixes_integers
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:38:09.73669+00:00
-- url     : https://prove2.me/theorems/316347ec-6f98-537b-8798-2f19ffa9724d
-- title:
--   T: level galois fixes integers
-- statement:
--   The T construction uses the level galois fixes integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelGaloisFixesIntegersStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelGaloisFixesIntegersStatement.lean#L6-L7

import Mathlib
import Definitions.hex_b4.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelGaloisFixesIntegers
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_8b.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelGaloisFixesIntegersStatement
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

theorem GlobalTheory.T.level_galois_fixes_integers : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ} (h : LevHyp l K M) (k : ℕ), ∀ g (a : OK l K), (lev h k).σA g (algebraMap (OK l K) (lev h k).A a) = algebraMap (OK l K) (lev h k).A a := by sorry

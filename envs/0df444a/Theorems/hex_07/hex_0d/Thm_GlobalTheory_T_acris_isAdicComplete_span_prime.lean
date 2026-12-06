-- Prove2me | Theorems.hex_07.hex_0d.Thm_GlobalTheory_T_acris_isAdicComplete_span_prime
-- name    : GlobalTheory.T.acris_isAdicComplete_span_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:39:31.505624+00:00
-- url     : https://prove2.me/theorems/070dc8bd-4898-56b5-9edc-46d4d0401077
-- title:
--   T: acris is Adic Complete span prime
-- statement:
--   The T construction uses the acris is Adic Complete span prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AcrisIsAdicCompleteStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AcrisIsAdicCompleteStatement.lean#L7-L8

import Mathlib
import Definitions.hex_eb.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisIsAdicComplete
import Definitions.hex_6f.hex_4c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PullT
import Definitions.hex_a5.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisIsAdicCompleteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.acris_isAdicComplete_span_prime : ∀ {l : ℕ} [Fact l.Prime], IsAdicComplete (Ideal.span {(l : Acris l)}) (Acris l) := by sorry

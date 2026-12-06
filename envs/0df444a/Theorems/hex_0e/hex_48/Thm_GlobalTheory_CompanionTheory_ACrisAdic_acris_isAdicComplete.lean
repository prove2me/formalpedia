-- Prove2me | Theorems.hex_0e.hex_48.Thm_GlobalTheory_CompanionTheory_ACrisAdic_acris_isAdicComplete
-- name    : GlobalTheory.CompanionTheory.ACrisAdic.acris_isAdicComplete
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T23:29:03.848485+00:00
-- url     : https://prove2.me/theorems/0e4809b7-233e-5a14-9104-73740cb23ad7
-- title:
--   ACris Adic: acris is Adic Complete
-- statement:
--   The ACris Adic construction uses the acris is Adic Complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AcrisIsAdicComplete.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AcrisIsAdicComplete.lean#L8-L11

import Mathlib
import Definitions.hex_6f.hex_4c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PullT
import Definitions.hex_eb.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisIsAdicComplete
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ACrisAdic

theorem GlobalTheory.CompanionTheory.ACrisAdic.acris_isAdicComplete :
    ∀ {l : ℕ} [Fact l.Prime], IsAdicComplete (Ideal.span {(l : Acris l)}) (Acris l) := by sorry

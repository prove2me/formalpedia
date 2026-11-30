-- Prove2me | Theorems.hex_45.hex_d3.Thm_GlobalTheory_CompanionTheory_ComplReg_isCompl_nonZeroDivisor
-- name    : GlobalTheory.CompanionTheory.ComplReg.isCompl_nonZeroDivisor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:31:00.384415+00:00
-- url     : https://prove2.me/theorems/45d38090-e0e8-50f6-8c83-715f56bd0878
-- title:
--   Compl Reg: is Compl non Zero Divisor
-- statement:
--   The Compl Reg construction uses the is Compl non Zero Divisor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsComplNonZeroDivisor.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsComplNonZeroDivisor.lean#L8-L11

import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_07.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonZeroDivisorOfDenseOfStrict
import Definitions.hex_62.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsComplNonZeroDivisor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ComplReg

theorem GlobalTheory.CompanionTheory.ComplReg.isCompl_nonZeroDivisor : ∀ (B : Type) [CommRing B] (T : Type) [CommRing T] (π : B) (g : B →+* T),
    IsCompl π g → π ∈ nonZeroDivisors B → g π ∈ nonZeroDivisors T := by sorry

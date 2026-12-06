-- Prove2me | Theorems.hex_05.hex_89.Thm_GlobalTheory_CompanionTheory_FlatW_eq_zero_of_pow_mul_eq_zero
-- name    : GlobalTheory.CompanionTheory.FlatW.eq_zero_of_pow_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:38:44.620949+00:00
-- url     : https://prove2.me/theorems/05899def-dea5-54b5-8f40-37d03e3ff44b
-- title:
--   Flat W: eq zero of pow mul eq zero
-- statement:
--   The Flat W construction uses the eq zero of pow mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittAcrisFlat.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittAcrisFlat.lean#L8-L16

import Mathlib
import Definitions.hex_6f.hex_4c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PullT
import Definitions.hex_1d.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittAcrisFlat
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FlatW

theorem GlobalTheory.CompanionTheory.FlatW.eq_zero_of_pow_mul_eq_zero {l : ℕ} [Fact l.Prime] (m : ℕ) {x : Acris l}
    (h : (l : Acris l) ^ m * x = 0) : x = 0 := by sorry

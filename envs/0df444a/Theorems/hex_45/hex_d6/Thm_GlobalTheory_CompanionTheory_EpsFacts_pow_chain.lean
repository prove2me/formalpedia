-- Prove2me | Theorems.hex_45.hex_d6.Thm_GlobalTheory_CompanionTheory_EpsFacts_pow_chain
-- name    : GlobalTheory.CompanionTheory.EpsFacts.pow_chain
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:02:18.477109+00:00
-- url     : https://prove2.me/theorems/45d6f3a7-a396-53e2-a76d-7523c2383fe3
-- title:
--   Eps Facts: pow chain
-- statement:
--   The Eps Facts construction uses the pow chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EpsilonCyclotomicElementProperties.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EpsilonCyclotomicElementProperties.lean#L22-L27

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_5c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectionIsUnitOfCoeffZero
import Definitions.hex_42.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsilonCyclotomicElementProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsFacts
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.EpsFacts.pow_chain {M : Type*} [Monoid M] {m : ℕ} (e : ℕ → M) (hs : ∀ k, e (k + 1) ^ m = e k) (k j : ℕ) :
    e (k + j) ^ m ^ j = e k := by sorry

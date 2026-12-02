-- Prove2me | Theorems.hex_26.hex_5c.Thm_GlobalTheory_CompanionTheory_LogEpsP_acrisZero_image_divided_power
-- name    : GlobalTheory.CompanionTheory.LogEpsP.acrisZero_image_divided_power
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:44:43.503292+00:00
-- url     : https://prove2.me/theorems/265c8a22-1b0b-585c-899f-cfa0fc27e150
-- title:
--   Log Eps P: acris Zero image divided power
-- statement:
--   The Log Eps P construction uses the acris Zero image divided power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AcrisZeroImageDividedPower.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AcrisZeroImageDividedPower.lean#L35-L37

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_c5.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisZeroImageDividedPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LogEpsP
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.LogEpsP.acrisZero_image_divided_power (A : PAlg l) (k : ℕ) {x : Ainf l} (hx : x ∈ RingHom.ker (theta0 l)) :
    (A.cris0 (ACris.dpowZero hx k)).1 = dpw k (WittVector.map A.s x) := by sorry

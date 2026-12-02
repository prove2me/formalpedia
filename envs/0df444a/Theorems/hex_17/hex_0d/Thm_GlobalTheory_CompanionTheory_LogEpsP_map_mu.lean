-- Prove2me | Theorems.hex_17.hex_0d.Thm_GlobalTheory_CompanionTheory_LogEpsP_map_mu
-- name    : GlobalTheory.CompanionTheory.LogEpsP.map_mu
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:44:44.311667+00:00
-- url     : https://prove2.me/theorems/170dc99d-9bd6-50df-ba7d-3f3508bc44da
-- title:
--   Log Eps P: map mu
-- statement:
--   The Log Eps P construction uses the map mu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AcrisZeroImageDividedPower.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AcrisZeroImageDividedPower.lean#L39-L41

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

theorem GlobalTheory.CompanionTheory.LogEpsP.map_mu (A : PAlg l) (e : Ob l) :
    WittVector.map A.s (AInf.mu (K := ℂ_[l]) (p := l) e) = WittVector.teichmuller l (A.s e) - 1 := by sorry

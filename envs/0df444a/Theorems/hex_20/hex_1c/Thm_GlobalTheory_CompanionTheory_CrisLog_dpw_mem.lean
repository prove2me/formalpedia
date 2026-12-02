-- Prove2me | Theorems.hex_20.hex_1c.Thm_GlobalTheory_CompanionTheory_CrisLog_dpw_mem
-- name    : GlobalTheory.CompanionTheory.CrisLog.dpw_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:44:48.774086+00:00
-- url     : https://prove2.me/theorems/201c31de-f555-5baf-a827-747e33215d0d
-- title:
--   Cris Log: dpw mem
-- statement:
--   The Cris Log construction uses the dpw mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLogUnique.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLogUnique.lean#L31-L34

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_14.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLogUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CrisLog
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.CrisLog.dpw_mem (A : PAlg l) {x : A.W} (hx : A.th x = 0) (k : ℕ) : dpw k x ∈ A.Acr0 := by sorry

-- Prove2me | Theorems.hex_48.hex_06.Thm_GlobalTheory_CompanionTheory_CrisLog_isLog_local
-- name    : GlobalTheory.CompanionTheory.CrisLog.isLog_local
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:44:48.857812+00:00
-- url     : https://prove2.me/theorems/4806e506-9319-552e-ab87-17e52c22a38a
-- title:
--   Cris Log: is Log local
-- statement:
--   The Cris Log construction uses the is Log local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLogUnique.lean#L47-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLogUnique.lean#L47-L63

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

theorem GlobalTheory.CompanionTheory.CrisLog.isLog_local (A : PAlg l) (n : ℕ) (e w w' : A.W) (y y' : A.Acr n) (he : IsIdempotentElem e)
    (h : e * w = e * w') (hy : IsLog A n w y) (hy' : IsLog A n w' y') :
    A.toAcr n e * y = A.toAcr n e * y' := by sorry

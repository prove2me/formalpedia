-- Prove2me | Theorems.hex_26.hex_3f.Thm_GlobalTheory_CompanionTheory_ContAcr_witt_mem
-- name    : GlobalTheory.CompanionTheory.ContAcr.witt_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:55:42.317877+00:00
-- url     : https://prove2.me/theorems/263f3c0a-bb82-5b80-a78f-e819be76e1bb
-- title:
--   Cont Acr: witt mem
-- statement:
--   The Cont Acr construction uses the witt mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousFunctionsPeriodRingSeparation.lean#L129-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousFunctionsPeriodRingSeparation.lean#L129-L141

import Mathlib
import Definitions.hex_68.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversal
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_7f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFunctionsPeriodRingSeparation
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
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContAcr
open TopologicalSpace
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.ContAcr.witt_mem (D : PAlg l) (S : Subring D.W) (h2 : ∀ g, WittVector.teichmuller l g ∈ S) (k : ℕ) (w : D.W) :
    ∃ t ∈ S, ∃ r, w = t + (l : D.W) ^ k * r := by sorry

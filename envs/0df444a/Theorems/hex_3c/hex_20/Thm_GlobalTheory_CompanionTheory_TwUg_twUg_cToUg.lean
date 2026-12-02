-- Prove2me | Theorems.hex_3c.hex_20.Thm_GlobalTheory_CompanionTheory_TwUg_twUg_cToUg
-- name    : GlobalTheory.CompanionTheory.TwUg.twUg_cToUg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:44:42.208898+00:00
-- url     : https://prove2.me/theorems/3c2022b8-4559-56c4-b3d7-8bdc9b7c4b4f
-- title:
--   Tw Ug: tw Ug c To Ug
-- statement:
--   The Tw Ug construction uses the tw Ug c To Ug property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwUgCompAlgebraMap.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwUgCompAlgebraMap.lean#L16-L29

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_31.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwUgCompAlgebraMap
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwUg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem GlobalTheory.CompanionTheory.TwUg.twUg_cToUg (σ : Gal(PadicAlgCl l/K)) (A : PAlg l) (x : ℂ_[l]) :
    twUg σ A ((PAlg.tw σ A).cToUg x) = A.cToUg (galCp σ x) := by sorry

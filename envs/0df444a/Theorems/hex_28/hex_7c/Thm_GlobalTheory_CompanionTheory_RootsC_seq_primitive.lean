-- Prove2me | Theorems.hex_28.hex_7c.Thm_GlobalTheory_CompanionTheory_RootsC_seq_primitive
-- name    : GlobalTheory.CompanionTheory.RootsC.seq_primitive
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:44:41.235463+00:00
-- url     : https://prove2.me/theorems/287c139c-aa26-5965-b528-b00b58556638
-- title:
--   Roots C: seq primitive
-- statement:
--   The Roots C construction uses the seq primitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPrimitiveCl.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPrimitiveCl.lean#L18-L29

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_f1.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimitiveCl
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RootsC
variable {l : ℕ} [hl : Fact l.Prime]

theorem GlobalTheory.CompanionTheory.RootsC.seq_primitive (n : ℕ) : IsPrimitiveRoot (rootSeq l n) (l ^ n) := by sorry

-- Prove2me | Theorems.hex_01.hex_f4.Thm_GlobalTheory_CompanionTheory_RootAdjoin_nonempty_rootExt
-- name    : GlobalTheory.CompanionTheory.RootAdjoin.nonempty_rootExt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:31:21.843807+00:00
-- url     : https://prove2.me/theorems/01f49924-f1ef-5df5-8881-a3bf573be704
-- title:
--   Root Adjoin: nonempty root Ext
-- statement:
--   The Root Adjoin construction uses the nonempty root Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UZeroApplySelf.lean#L422-L426
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UZeroApplySelf.lean#L422-L426

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_d2.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UZeroApplySelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RootAdjoin
variable {p : ℕ} [NeZero p]
variable {D : Type} [CommRing D] {d : ℕ} (t : Fin d → D)
open AddMonoidAlgebra

theorem GlobalTheory.CompanionTheory.RootAdjoin.nonempty_rootExt : ∀ (p : ℕ), p.Prime → ∀ (D : Type) [CommRing D] {d : ℕ} (t : Fin d → D),
    Nonempty (RootExt p D t) := by sorry

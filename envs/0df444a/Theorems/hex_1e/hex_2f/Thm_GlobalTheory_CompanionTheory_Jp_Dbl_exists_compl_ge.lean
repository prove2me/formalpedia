-- Prove2me | Theorems.hex_1e.hex_2f.Thm_GlobalTheory_CompanionTheory_Jp_Dbl_exists_compl_ge
-- name    : GlobalTheory.CompanionTheory.Jp.Dbl.exists_compl_ge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:53:30.956809+00:00
-- url     : https://prove2.me/theorems/1e2f52f6-2158-5463-86f9-8a77ca25185d
-- title:
--   Dbl: exists compl ge
-- statement:
--   The Dbl construction uses the exists compl ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicDoubleCosetOfEqualCorank.lean#L48-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicDoubleCosetOfEqualCorank.lean#L48-L65

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_73.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicDoubleCosetOfEqualCorank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Jp Module
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Dbl
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k V]

theorem GlobalTheory.CompanionTheory.Jp.Dbl.exists_compl_ge (S A : Submodule k V) (h : Disjoint S A) :
    ∃ R : Submodule k V, IsCompl S R ∧ A ≤ R := by sorry

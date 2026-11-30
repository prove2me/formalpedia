-- Prove2me | Theorems.hex_2e.hex_75.Thm_GlobalTheory_CompanionTheory_Jp_Dbl_hodgeTateLatticePoint_finrank_tateModule
-- name    : GlobalTheory.CompanionTheory.Jp.Dbl.hodgeTateLatticePoint_finrank_tateModule
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:53:28.346678+00:00
-- url     : https://prove2.me/theorems/2e755fef-0d7e-5f1a-bbd2-124eedfc3363
-- title:
--   Dbl: hodge Tate Lattice Point finrank tate Module
-- statement:
--   The Dbl construction uses the hodge Tate Lattice Point finrank tate Module property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicDoubleCosetOfEqualCorank.lean#L139-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicDoubleCosetOfEqualCorank.lean#L139-L140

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
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.Jp.Dbl.hodgeTateLatticePoint_finrank_tateModule (g : GL (Ix n) k) : finrank k (LinearMap.range (phi g)) = n := by sorry

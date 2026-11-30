-- Prove2me | Theorems.hex_42.hex_d8.Thm_GlobalTheory_CompanionTheory_Rodier_blk_comp_wOpen_antitone
-- name    : GlobalTheory.CompanionTheory.Rodier.blk_comp_wOpen_antitone
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:14:24.714981+00:00
-- url     : https://prove2.me/theorems/42d875d4-74c5-5954-ba27-e6d06776da62
-- title:
--   Rodier: blk comp w Open antitone
-- statement:
--   The Rodier construction uses the blk comp w Open antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdjacentDescentOrOpenCell.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdjacentDescentOrOpenCell.lean#L24-L31

import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_65.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenFns
import Definitions.hex_07.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjacentDescentOrOpenCell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Leib GlobalTheory.CompanionTheory.Rodier
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Rodier

theorem GlobalTheory.CompanionTheory.Rodier.blk_comp_wOpen_antitone {h N : ℕ} (d : Fin h → ℕ) (hd : ∑ a, d a = N) :
    Antitone (blk (stdBlocks d hd) ∘ wOpen d hd) := by sorry

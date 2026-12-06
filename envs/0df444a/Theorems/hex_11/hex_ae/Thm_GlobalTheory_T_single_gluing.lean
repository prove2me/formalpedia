-- Prove2me | Theorems.hex_11.hex_ae.Thm_GlobalTheory_T_single_gluing
-- name    : GlobalTheory.T.single_gluing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:15:39.996846+00:00
-- url     : https://prove2.me/theorems/11aeb828-7e04-5259-a5bc-364eedd6b70a
-- title:
--   T: single gluing
-- statement:
--   The T construction uses the single gluing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleGluingStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleGluingStatement.lean#L7-L8

import Mathlib
import Definitions.hex_1e.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SingleGluing
import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_92.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SingleGluingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.EGlue
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.single_gluing : GlobalTheory.CompanionTheory.EGlue.PairSlices → GlobalTheory.CompanionTheory.EGlue.PairRestrict → GlobalTheory.CompanionTheory.EGlue.PairFD → GlobalTheory.CompanionTheory.EGlue.SliceType → GlobalTheory.CompanionTheory.EGlue.PairStep₁ → GlobalTheory.CompanionTheory.EGlue.PairStep₂ → GlobalTheory.CompanionTheory.EGlue.HullGen → GlobalTheory.CompanionTheory.EGlue.CapEquiv → GlobalTheory.CompanionTheory.EGlue.OneStep := by sorry

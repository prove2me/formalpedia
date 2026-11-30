-- Prove2me | Theorems.hex_35.hex_ce.Thm_GlobalTheory_CompanionTheory_WhitRank_finrank_piTensorProduct_eq_prod
-- name    : GlobalTheory.CompanionTheory.WhitRank.finrank_piTensorProduct_eq_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:08:07.458129+00:00
-- url     : https://prove2.me/theorems/35ce2814-7aba-5790-ac24-74348e7b5004
-- title:
--   Whit Rank: finrank pi Tensor Product eq prod
-- statement:
--   The Whit Rank construction uses the finrank pi Tensor Product eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinrankEqProdOfNonemptyEquiv.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinrankEqProdOfNonemptyEquiv.lean#L11-L16

import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_f2.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinrankEqProdOfNonemptyEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Leib
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitRank

theorem GlobalTheory.CompanionTheory.WhitRank.finrank_piTensorProduct_eq_prod {ι : Type} [Fintype ι] (E : ι → Type) [∀ i, AddCommGroup (E i)]
    [∀ i, Module ℂ (E i)] : Module.finrank ℂ (⨂[ℂ] i, E i) = ∏ i, Module.finrank ℂ (E i) := by sorry

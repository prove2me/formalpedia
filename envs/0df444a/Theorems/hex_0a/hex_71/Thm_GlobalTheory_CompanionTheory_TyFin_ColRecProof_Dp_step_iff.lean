-- Prove2me | Theorems.hex_0a.hex_71.Thm_GlobalTheory_CompanionTheory_TyFin_ColRecProof_Dp_step_iff
-- name    : GlobalTheory.CompanionTheory.TyFin.ColRecProof.Dp_step_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:26:29.57674+00:00
-- url     : https://prove2.me/theorems/0a710e85-1d74-5c82-8ee5-b87f76d0a41a
-- title:
--   Col Rec Proof: Dp step iff
-- statement:
--   The Col Rec Proof construction uses the Dp step iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnRecursion.lean#L152-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnRecursion.lean#L152-L155

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_9c.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PatternGroupStatementStatement
import Definitions.hex_95.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSymmetryStatement
import Definitions.hex_a3.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExchangeStatement
import Definitions.hex_17.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnRecursion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Ty.Fin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFin
open GlobalTheory.CompanionTheory.TyFin.ColRecProof
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem GlobalTheory.CompanionTheory.TyFin.ColRecProof.Dp_step_iff {N k a : ℕ} (ha : a < k) (hk : k < N) (i j : Fin N) :
    Dp N k a i j ↔ Dp N k (a + 1) i j ∧ ¬ (i = ⟨a, ha.trans hk⟩ ∧ j = ⟨k, hk⟩) := by sorry

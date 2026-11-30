-- Prove2me | Theorems.hex_10.hex_29.Thm_GlobalTheory_CompanionTheory_TyFin_ColRecProof_mul_one_add_single
-- name    : GlobalTheory.CompanionTheory.TyFin.ColRecProof.mul_one_add_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:26:26.024692+00:00
-- url     : https://prove2.me/theorems/1029fcd0-e102-528b-9a34-1cf1ba38e28d
-- title:
--   Col Rec Proof: mul one add single
-- statement:
--   The Col Rec Proof construction uses the mul one add single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnRecursion.lean#L183-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnRecursion.lean#L183-L190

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

theorem GlobalTheory.CompanionTheory.TyFin.ColRecProof.mul_one_add_single {N : ℕ} (b k : Fin N) (s : K) (M : Matrix (Fin N) (Fin N) K) (i j : Fin N) :
    (M * (1 + Matrix.single b k s)) i j = M i j + if j = k then M i b * s else 0 := by sorry

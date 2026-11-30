-- Prove2me | Theorems.hex_07.hex_2a.Thm_GlobalTheory_CompanionTheory_TyFin_ColRecProof_xs_conj_apply
-- name    : GlobalTheory.CompanionTheory.TyFin.ColRecProof.xs_conj_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:22:58.268063+00:00
-- url     : https://prove2.me/theorems/072a6b70-50d8-5a74-89c0-0bec6972c52c
-- title:
--   Col Rec Proof: xs conj apply
-- statement:
--   The Col Rec Proof construction uses the xs conj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnRecursion.lean#L221-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnRecursion.lean#L221-L228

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

theorem GlobalTheory.CompanionTheory.TyFin.ColRecProof.xs_conj_apply {N : ℕ} (b k : Fin N) (hbk : b ≠ k) (s : K) (u : GL (Fin N) K) (i j : Fin N) :
    ((xs b k hbk s * u * (xs b k hbk s)⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) i j =
      ((u : Matrix (Fin N) (Fin N) K) i j + if i = b then s * (u : Matrix (Fin N) (Fin N) K) k j else 0) +
        if j = k then ((u : Matrix (Fin N) (Fin N) K) i b +
          if i = b then s * (u : Matrix (Fin N) (Fin N) K) k b else 0) * (-s) else 0 := by sorry

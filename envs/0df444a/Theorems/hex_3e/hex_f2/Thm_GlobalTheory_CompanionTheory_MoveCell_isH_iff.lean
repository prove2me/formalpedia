-- Prove2me | Theorems.hex_3e.hex_f2.Thm_GlobalTheory_CompanionTheory_MoveCell_isH_iff
-- name    : GlobalTheory.CompanionTheory.MoveCell.isH_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:00:56.03603+00:00
-- url     : https://prove2.me/theorems/3ef21597-7a52-5a97-a37e-fcae10af0572
-- title:
--   Move Cell: is H iff
-- statement:
--   The Move Cell construction uses the is H iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteBadScalar.lean#L113-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteBadScalar.lean#L113-L116

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_75.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfComps
import Definitions.hex_ef.hex_a9.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_NormOne
import Definitions.hex_32.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteBadScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MoveCell
open Matrix Polynomial
variable {n : Type} [Fintype n] [DecidableEq n] {E : Type} [Field E] [CharZero E]

theorem GlobalTheory.CompanionTheory.MoveCell.isH_iff (σ : E →+* E) (y : Matrix n n E) : IsH σ y ↔ ∀ i j, σ (y j i) = y i j := by sorry

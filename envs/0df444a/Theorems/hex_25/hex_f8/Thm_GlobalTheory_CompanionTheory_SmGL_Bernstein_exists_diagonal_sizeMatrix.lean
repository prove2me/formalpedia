-- Prove2me | Theorems.hex_25.hex_f8.Thm_GlobalTheory_CompanionTheory_SmGL_Bernstein_exists_diagonal_sizeMatrix
-- name    : GlobalTheory.CompanionTheory.SmGL.Bernstein.exists_diagonal_sizeMatrix
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:20:06.306287+00:00
-- url     : https://prove2.me/theorems/25f87c38-111c-597d-be72-fd228c032c18
-- title:
--   Bernstein: exists diagonal size Matrix
-- statement:
--   The Bernstein construction uses the exists diagonal size Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetInducedTwoCharacters.lean#L39-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetInducedTwoCharacters.lean#L39-L56

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_2d.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationUniqueSubquotientStatement
import Definitions.hex_b5.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellFunctorNonscalarOffdiagStatement
import Definitions.hex_64.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellFunctorScalarDiagonalStatement
import Definitions.hex_00.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetInducedTwoCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmGL GlobalTheory.CompanionTheory.SmGL.Bernstein

theorem GlobalTheory.CompanionTheory.SmGL.Bernstein.exists_diagonal_sizeMatrix (a b : ℕ) :
    ∃ D : SizeMatrix (Two (Fin a) (Fin b)) (Two (Fin a) (Fin b)),
      ∀ B : SizeMatrix (Two (Fin a) (Fin b)) (Two (Fin a) (Fin b)), B = D ↔ B.1 false true = 0 := by sorry

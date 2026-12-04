-- Prove2me | Theorems.hex_1b.hex_26.Thm_GlobalTheory_CompanionTheory_MoveCell_det_idem
-- name    : GlobalTheory.CompanionTheory.MoveCell.det_idem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:00:28.868057+00:00
-- url     : https://prove2.me/theorems/1b26ab43-48da-5f99-b382-da45acdabb8c
-- title:
--   Move Cell: det idem
-- statement:
--   The Move Cell construction uses the det idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteBadScalar.lean#L67-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteBadScalar.lean#L67-L103

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_75.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfComps
import Definitions.hex_ef.hex_a9.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_NormOne
import Definitions.hex_32.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteBadScalar
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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
variable {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.CompanionTheory.MoveCell.det_idem {R : Type} [CommRing R] (e : R) (he : e * e = e) (M : Matrix n n R) :
    ((1 - e) • (1 : Matrix n n R) + e • M).det = 1 - e + e * M.det := by sorry

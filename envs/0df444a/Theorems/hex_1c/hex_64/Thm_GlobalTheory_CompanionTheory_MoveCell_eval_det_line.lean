-- Prove2me | Theorems.hex_1c.hex_64.Thm_GlobalTheory_CompanionTheory_MoveCell_eval_det_line
-- name    : GlobalTheory.CompanionTheory.MoveCell.eval_det_line
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:00:35.37156+00:00
-- url     : https://prove2.me/theorems/1c64f0b2-5d81-5975-bf51-bc54e13823b2
-- title:
--   Move Cell: eval det line
-- statement:
--   The Move Cell construction uses the eval det line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteBadScalar.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteBadScalar.lean#L16-L23

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_75.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfComps
import Definitions.hex_ef.hex_a9.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_NormOne
import Definitions.hex_32.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteBadScalar
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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

theorem GlobalTheory.CompanionTheory.MoveCell.eval_det_line {Ω : Type} [CommRing Ω] (A B : Matrix n n Ω) (x : Ω) :
    ((A.map C + (X : Polynomial Ω) • B.map C).det).eval x = (A + x • B).det := by sorry

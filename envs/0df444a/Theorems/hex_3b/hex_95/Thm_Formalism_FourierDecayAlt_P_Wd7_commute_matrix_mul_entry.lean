-- Prove2me | Theorems.hex_3b.hex_95.Thm_Formalism_FourierDecayAlt_P_Wd7_commute_matrix_mul_entry
-- name    : Formalism.FourierDecayAlt.P.Wd7.commute_matrix_mul_entry
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T21:46:29.918909+00:00
-- url     : https://prove2.me/theorems/3b958e86-c001-4096-8842-a502e086ca86
-- title:
--   Wd7: commute matrix mul entry
-- statement:
--   The Wd7 construction uses the commute matrix mul entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ScalarCommuteTransposedRMatrixEntry.lean#L526-L529
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ScalarCommuteTransposedRMatrixEntry.lean#L526-L529

import Definitions.hex_b5.hex_47.Def_Formalism_HermitianCurvature_StatementWd
import Definitions.hex_9c.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EntryCommuteTransposedRMatrix
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Wd7
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.W Formalism.FourierDecayAlt.Wd
variable {K A S : Type} [Field K] [StarRing K] [Ring A] [StarRing A] [Algebra K A] [StarModule K A]
  [Fintype S] [DecidableEq S]

theorem Formalism.FourierDecayAlt.P.Wd7.commute_matrix_mul_entry {b : SlopeTestRemainingChoices S A} {M N : M2 (SlopeTestRemainingChoices S A)} (hM : ∀ i j, Commute b (M i j))
    (hN : ∀ i j, Commute b (N i j)) (i j : Fin 2) : Commute b ((M * N) i j) := by sorry

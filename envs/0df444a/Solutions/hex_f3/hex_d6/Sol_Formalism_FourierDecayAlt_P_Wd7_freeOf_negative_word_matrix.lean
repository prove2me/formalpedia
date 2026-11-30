-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Wd7.freeOf_negative_word_matrix
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T22:13:02.196815+00:00
-- url     : https://prove2.me/submissions/415374a6-6087-481f-a5fa-7e4f946f392c

import Definitions.hex_b5.hex_47.Def_Formalism_HermitianCurvature_StatementWd
import Definitions.hex_9c.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EntryCommuteTransposedRMatrix
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Theorems.hex_44.hex_4a.Thm_Formalism_FourierDecayAlt_P_Wd7_freeOf2_mul
import Theorems.hex_07.hex_18.Thm_Formalism_FourierDecayAlt_P_Wd7_freeOf2_one
import Theorems.hex_a3.hex_bd.Thm_Formalism_FourierDecayAlt_P_Wd7_freeOf2_rmatrix_transpose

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
namespace Formalism.FourierDecayAlt.P.Wd7
theorem _root_.solution {c : S} (w : List (Letter K S)) (hc : c ∉ w.map Letter.intersection_update_fsHerm_neg_one) (Y : K) :
    FreeOf2 c (Xm w Y : M2 (SlopeTestRemainingChoices S A)) := by
  induction w with
  | nil => exact freeOf2_one c
  | cons l w ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hc
    by_cases h : l.plus
    · simp only [Xm, h, if_true]
      exact ih hc.2
    · simp only [Xm, h]
      exact freeOf2_mul (freeOf2_rmatrix_transpose hc.1 _) (ih hc.2)
end Formalism.FourierDecayAlt.P.Wd7

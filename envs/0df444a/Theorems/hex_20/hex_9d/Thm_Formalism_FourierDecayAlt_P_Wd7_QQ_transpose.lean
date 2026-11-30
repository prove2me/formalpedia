-- Prove2me | Theorems.hex_20.hex_9d.Thm_Formalism_FourierDecayAlt_P_Wd7_QQ_transpose
-- name    : Formalism.FourierDecayAlt.P.Wd7.QQ_transpose
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T21:46:01.466806+00:00
-- url     : https://prove2.me/theorems/209d0260-8bcf-4056-872b-aac1e940bff8
-- title:
--   Wd7: QQ transpose
-- statement:
--   The Wd7 construction uses the QQ transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ScalarCommuteTransposedRMatrixEntry.lean#L626-L641
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ScalarCommuteTransposedRMatrixEntry.lean#L626-L641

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

theorem Formalism.FourierDecayAlt.P.Wd7.QQ_transpose (σ : Site A) (hσ : IsSite σ) (Q : M2 A) (Y : K)
    (hQ : ∀ i j, ∀ x ∈ ops σ, Commute (Q i j) x) :
    ((Ts σ Y)ᴴ * Q * Ts σ Y)ᵀ = (Ts σ Y)ᵀ * Qᵀ * (Ts σ Y).map star := by sorry

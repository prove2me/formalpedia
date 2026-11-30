-- Prove2me | Theorems.hex_2b.hex_3b.Thm_Formalism_MainNotions_flipTwoThree_matrix_mul_factor_through_inv
-- name    : Formalism.MainNotions.flipTwoThree.matrix_mul_factor_through_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:05:34.605879+00:00
-- url     : https://prove2.me/theorems/2b3b967a-ec53-5832-abc6-68eec22fe4ce
-- title:
--   flip Two Three: matrix mul factor through inv
-- statement:
--   The flip Two Three construction uses the matrix mul factor through inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L466-L470
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L466-L470

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset

theorem Formalism.MainNotions.flipTwoThree.matrix_mul_factor_through_inv {l m n : Type} [Fintype l] [Fintype m] [Fintype n] [DecidableEq l] [DecidableEq m] [DecidableEq n]
    (P : Matrix l l ℂ) (A : Matrix l m ℂ) (Y : Matrix m m ℂ) (B : Matrix m n ℂ) (Z : Matrix n n ℂ)
    (h : Y * Y⁻¹ = 1) : P * (A * B) * Z = (P * A * Y) * (Y⁻¹ * B * Z) := by sorry

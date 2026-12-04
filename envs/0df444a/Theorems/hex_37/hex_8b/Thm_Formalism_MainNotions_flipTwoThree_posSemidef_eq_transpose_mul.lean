-- Prove2me | Theorems.hex_37.hex_8b.Thm_Formalism_MainNotions_flipTwoThree_posSemidef_eq_transpose_mul
-- name    : Formalism.MainNotions.flipTwoThree.posSemidef_eq_transpose_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:26:12.145101+00:00
-- url     : https://prove2.me/theorems/378b7ccf-82d0-5f02-bdba-06a4701ba245
-- title:
--   flip Two Three: pos Semidef eq transpose mul
-- statement:
--   The flip Two Three construction uses the pos Semidef eq transpose mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TotallyPositiveTraceGeOfNormDiscr.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TotallyPositiveTraceGeOfNormDiscr.lean#L20-L24

import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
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
open Module
open scoped InnerProductSpace Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

theorem Formalism.MainNotions.flipTwoThree.posSemidef_eq_transpose_mul {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (hG : G.PosSemidef) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ, G = A.transpose * A := by sorry

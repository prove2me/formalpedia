-- Prove2me | Theorems.hex_13.hex_60.Thm_Formalism_MainNotions_flipTwoThree_sum_weight_eq_colAbs
-- name    : Formalism.MainNotions.flipTwoThree.sum_weight_eq_colAbs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:26:20.928273+00:00
-- url     : https://prove2.me/theorems/13607030-e88c-5945-8d2c-93c4ec1f2ad0
-- title:
--   flip Two Three: sum weight eq col Abs
-- statement:
--   The flip Two Three construction uses the sum weight eq col Abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TotallyPositiveTraceGeOfNormDiscr.lean#L1217-L1221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TotallyPositiveTraceGeOfNormDiscr.lean#L1217-L1221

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
open Module NumberField Formalism.BasicNotions IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.flipTwoThree.sum_weight_eq_colAbs (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) :
    (∑ i : Fin (D.R.N 0), ((((D.fm u).lam 0 τ).w i : ℤ) : ℝ)) = colAbs D u τ := by sorry

-- Prove2me | Theorems.hex_09.hex_4c.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_deep_size
-- name    : Formalism.MainNotions.Gaps.SizeBoundsAlt.deep_size
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:03:43.706368+00:00
-- url     : https://prove2.me/theorems/094cfbbf-d79a-568e-9dd7-e658e85bded0
-- title:
--   Size Bounds Alt: deep size
-- statement:
--   The Size Bounds Alt construction uses the deep size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L514-L538
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean#L514-L538

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt

theorem Formalism.MainNotions.Gaps.SizeBoundsAlt.deep_size (t a0 LamW Lam0 lrw G Prw tableDegreeThreeBase Pd PO L F0 ka ld lnK lrd : ℝ) (ht : 1 ≤ t) (ha0 : 0 ≤ a0)
    (hG : 0 ≤ G) (hPrw : 0 ≤ Prw) (hPd : 0 ≤ Pd) (hPO : 0 ≤ PO) (hka : 1 ≤ ka) (hF0 : 0 ≤ F0)
    (hW : LamW ≤ G * L) (h0 : Lam0 ≤ G * F0) (hwt : a0 * L + F0 = ka + a0) (ha : a0 ≤ ka)
    (hrw : lrw ≤ Prw * (L - 1)) (hd : ld ≤ Pd) (hn : lnK ≤ PO) (hr : lrd ≤ PO) :
    a0 * (LamW + lrw) + Lam0 + (tableDegreeThreeBase * ka + Pd / 2) + (t * ld + (t - 1 / 2) * lnK) + lrd ≤
      (2 * G + Prw + tableDegreeThreeBase + (t + 1 / 2) * (Pd + PO)) * ka := by sorry

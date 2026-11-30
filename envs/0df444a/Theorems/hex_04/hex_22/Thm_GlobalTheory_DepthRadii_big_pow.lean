-- Prove2me | Theorems.hex_04.hex_22.Thm_GlobalTheory_DepthRadii_big_pow
-- name    : GlobalTheory.DepthRadii.big_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T18:22:02.458946+00:00
-- url     : https://prove2.me/theorems/042267e0-df1d-40be-9d61-11ca96843590
-- title:
--   Depth Radii: big pow
-- statement:
--   The Depth Radii construction uses the big pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSolutionOrdGeRadius.lean#L151-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSolutionOrdGeRadius.lean#L151-L164

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolutionOrdGeRadius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.DepthRadii

theorem GlobalTheory.DepthRadii.big_pow {p : ℝ} (hp : 3 ≤ p) (m : ℕ) :
    (p + 1) + ((m : ℝ) + 2) * (p ^ 2 - 1) ≤ p ^ (m + 3) := by sorry

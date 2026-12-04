-- Prove2me | Theorems.hex_0b.hex_a7.Thm_GlobalTheory_Cusp_Model_rank_minusHyp_plane
-- name    : GlobalTheory.Cusp.Model.rank_minusHyp_plane
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:51:23.098042+00:00
-- url     : https://prove2.me/theorems/0ba7aa28-8c0b-53ba-97af-465d6ab914f1
-- title:
--   Model: rank minus Hyp plane
-- statement:
--   The Model construction uses the rank minus Hyp plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ConstantOneNotCuspidalOfIsotropic.lean#L141-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ConstantOneNotCuspidalOfIsotropic.lean#L141-L143

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstantOneNotCuspidalOfIsotropic
import Theorems.hex_aa.hex_ea.Thm_GlobalTheory_Cusp_wittIndex_plane

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.Model
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.Mem.Th CuspDecay.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} (μ : Measure (GA D V)) [μ.IsHaarMeasure]

theorem GlobalTheory.Cusp.Model.rank_minusHyp_plane (D : D7) : (minusHyp (plane D) 1 (wittIndex_plane D).ge).rank = 0 := by sorry

-- Prove2me | Theorems.hex_2b.hex_dc.Thm_GlobalTheory_exists_common_pow
-- name    : GlobalTheory.exists_common_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:00:54.639898+00:00
-- url     : https://prove2.me/theorems/2bdc8bd6-a21a-536e-ba65-ec8e5dc52576
-- title:
--   Global Theory: exists common pow
-- statement:
--   The Global Theory construction uses the exists common pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsAmpleLBOfRelAmpleOfIsAffine.lean#L121-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsAmpleLBOfRelAmpleOfIsAffine.lean#L121-L129

import Mathlib
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {X Y : Scheme.{0}}
variable {L M : LB X}

theorem GlobalTheory.exists_common_pow {ι : Type*} [Finite ι] (n : ι → ℕ) (hn : ∀ i, 1 ≤ n i) (s : ∀ i, (lbPow L (n i)).Sec) :
    ∃ N, 1 ≤ N ∧ ∃ t : ι → (lbPow L N).Sec, ∀ i, nonzeroLocus (t i) = nonzeroLocus (s i) := by sorry

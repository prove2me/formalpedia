-- Prove2me | Theorems.hex_2c.hex_5c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HarmonicEigenCriterion_balancedFrameValue_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion.balancedFrameValue_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:02:23.238122+00:00
-- url     : https://prove2.me/theorems/2c5c8944-e46b-4352-a78f-83121a1e53b6
-- title:
--   Harmonic Eigen Criterion: balanced Frame Value iff
-- statement:
--   The Harmonic Eigen Criterion construction uses the balanced Frame Value iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HarmonicFixedCard.lean#L154-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HarmonicFixedCard.lean#L154-L159

import Mathlib
import Definitions.hex_3d.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BalancedFrameGauge
import Definitions.hex_95.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BiadditiveBalancedSeries
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicFixedCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion

theorem GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion.balancedFrameValue_iff : BalancedFrameGauge.BalancedFrameValue ↔ BiadditiveBalancedSeries.BiaddBalancedValue := by sorry

-- Prove2me | Theorems.hex_2c.hex_0c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HarmonicEigenCriterion_gauge_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion.gauge_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:40:15.43881+00:00
-- url     : https://prove2.me/theorems/2c0c2321-e750-4c9a-ba27-3ca4e5b570ed
-- title:
--   Harmonic Eigen Criterion: gauge iff
-- statement:
--   The Harmonic Eigen Criterion construction uses the gauge iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HarmonicFixedCard.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HarmonicFixedCard.lean#L53-L55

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
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
variable (k : Type) [CommRing k] [Algebra ℚ k] [Algebra R k]

theorem GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion.gauge_iff (B : FB R d O) (h : PS k 2 d) :
    BalancedFrameGauge.IsBalancedGauge k B h ↔ BiadditiveBalancedSeries.IsBiaddBalanced B k h := by sorry

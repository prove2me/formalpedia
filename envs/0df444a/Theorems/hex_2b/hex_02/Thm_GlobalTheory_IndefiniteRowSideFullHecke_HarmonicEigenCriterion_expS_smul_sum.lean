-- Prove2me | Theorems.hex_2b.hex_02.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HarmonicEigenCriterion_expS_smul_sum
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion.expS_smul_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:40:01.931181+00:00
-- url     : https://prove2.me/theorems/2b022ade-6496-40b5-9e41-57c345512c17
-- title:
--   Harmonic Eigen Criterion: exp S smul sum
-- statement:
--   The Harmonic Eigen Criterion construction uses the exp S smul sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HarmonicFixedCard.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HarmonicFixedCard.lean#L39-L44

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
variable {k : Type} [CommRing k] [Algebra ℚ k] {d n : ℕ}

theorem GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion.expS_smul_sum {ι : Type} [Fintype ι] (g : ι → PS k n d) (hg : ∀ i, constantCoeff (g i) = 0)
    (N : ℕ) : FB.expS k ((N : k) • ∑ i, g i) = ∏ i, FB.expS k (g i) ^ N := by sorry

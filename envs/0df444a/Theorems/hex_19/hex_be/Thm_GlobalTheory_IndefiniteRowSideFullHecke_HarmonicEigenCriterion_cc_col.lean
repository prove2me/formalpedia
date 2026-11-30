-- Prove2me | Theorems.hex_19.hex_be.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HarmonicEigenCriterion_cc_col
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion.cc_col
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:40:09.529464+00:00
-- url     : https://prove2.me/theorems/19be8c7d-f325-42ce-aae0-e0fe945c54de
-- title:
--   Harmonic Eigen Criterion: cc col
-- statement:
--   The Harmonic Eigen Criterion construction uses the cc col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HarmonicFixedCard.lean#L64-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HarmonicFixedCard.lean#L64-L75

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
omit [Algebra ℚ k]

theorem GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion.cc_col (B : FB R d O) {h : PS k 2 d} (h0 : ev (n := 1) ![0, pt k d 0] h = 0) (w0 : O) {n : ℕ}
    (b : Fin n) : constantCoeff (ev (n := n) ![pt k d b, comp1 (B.actK k w0) (pt k d b)] h) = 0 := by sorry

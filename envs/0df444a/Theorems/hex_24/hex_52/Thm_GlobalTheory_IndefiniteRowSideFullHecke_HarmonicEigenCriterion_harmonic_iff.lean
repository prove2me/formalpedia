-- Prove2me | Theorems.hex_24.hex_52.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HarmonicEigenCriterion_harmonic_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion.harmonic_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:37:43.215695+00:00
-- url     : https://prove2.me/theorems/2452a8bf-3863-4fb2-89c8-f645b8ada1a0
-- title:
--   Harmonic Eigen Criterion: harmonic iff
-- statement:
--   The Harmonic Eigen Criterion construction uses the harmonic iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HarmonicFixedCard.lean#L93-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HarmonicFixedCard.lean#L93-L95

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
variable {E : Type} [Field E] [NumberField E] {k : Type} [Field k]

theorem GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion.harmonic_iff [IsCMField E] (r : (E →+* k) → ℕ) {n : ℕ}
    (P : MvPolynomial ((Σ τ : E →+* k, Fin (r τ)) × Fin n) k) :
    BalancedFrameGauge.IsHarmonic r P ↔ BiadditiveBalancedSeries.IsHarmonic r P := by sorry

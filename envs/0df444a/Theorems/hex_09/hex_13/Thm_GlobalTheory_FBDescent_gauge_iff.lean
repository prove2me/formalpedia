-- Prove2me | Theorems.hex_09.hex_13.Thm_GlobalTheory_FBDescent_gauge_iff
-- name    : GlobalTheory.FBDescent.gauge_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T07:08:25.255538+00:00
-- url     : https://prove2.me/theorems/0913dfff-1488-57f8-80ee-4801f9f271df
-- title:
--   FBDescent: gauge iff
-- statement:
--   The FBDescent construction uses the gauge iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralChartFormalBiext.lean#L276-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralChartFormalBiext.lean#L276-L293

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_b4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonGaugeNabValBaseChange
import Definitions.hex_b1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartFormalBiext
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
open GlobalTheory GlobalTheory.FBDescent
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.FBMap
variable {R k : Type} [CommRing R] [CommRing k] {f : R →+* k} {d : ℕ}
variable {O : Type} [CommRing O]

theorem GlobalTheory.FBDescent.gauge_iff [StarRing O] (B' : FB R d O) (B : FB k d O) (F : Type) [CommRing F] [Algebra ℚ F]
    [Algebra R F] [Algebra k F] (hF : B'.FK F = B.FK F) (hA : ∀ a, B'.actK F a = B.actK F a)
    (h1 : FB.toK F B'.ph1 = FB.toK F B.ph1) (h2 : FB.toK F B'.ph2 = FB.toK F B.ph2)
    (hs : FB.toK F B'.sy = FB.toK F B.sy) (ha : ∀ a, FB.toK F (B'.ad a) = FB.toK F (B.ad a))
    (h : PS F 2 d) : B'.IsCanonGauge F h ↔ B.IsCanonGauge F h := by sorry

-- Prove2me | Theorems.hex_12.hex_40.Thm_GlobalTheory_FBDescent_exists_fb
-- name    : GlobalTheory.FBDescent.exists_fb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T07:07:48.915801+00:00
-- url     : https://prove2.me/theorems/12408b21-4c35-53a4-8d97-f467be33ab46
-- title:
--   FBDescent: exists fb
-- statement:
--   The FBDescent construction uses the exists fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralChartFormalBiext.lean#L256-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralChartFormalBiext.lean#L256-L266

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

theorem GlobalTheory.FBDescent.exists_fb [StarRing O] (hf : Function.Injective f) (B : FB k d O)
    (F : Pt R 2 d) (act : O → Pt R 1 d) (ph1 ph2 : PS R 3 d) (sy : PS R 2 d) (ad : O → PS R 2 d)
    (hF : ∀ j, B.G.F j = MvPowerSeries.map f (F j))
    (hA : ∀ a j, B.A.act a j = MvPowerSeries.map f (act a j))
    (h1 : B.ph1 = MvPowerSeries.map f ph1) (h2 : B.ph2 = MvPowerSeries.map f ph2)
    (hs : B.sy = MvPowerSeries.map f sy) (ha : ∀ a, B.ad a = MvPowerSeries.map f (ad a)) :
    ∃ B' : FB R d O, B'.G.F = F ∧ B'.A.act = act ∧ B'.ph1 = ph1 ∧ B'.ph2 = ph2 ∧ B'.sy = sy ∧ B'.ad = ad := by sorry

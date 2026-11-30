-- Prove2me | Theorems.hex_2f.hex_23.Thm_PositivityTheory_HtPt_KtwS_SectionsOverLocalization_exists_inv_of_span_eq
-- name    : PositivityTheory.HtPt.KtwS.SectionsOverLocalization.exists_inv_of_span_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:20:53.888152+00:00
-- url     : https://prove2.me/theorems/2f23587c-8190-567a-a0bc-65cb5fcd6483
-- title:
--   Sections Over Localization: exists inv of span eq
-- statement:
--   The Sections Over Localization construction uses the exists inv of span eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsAmpleBaseLocalizationEq.lean#L225-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsAmpleBaseLocalizationEq.lean#L225-L233

import Mathlib
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_e2.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosedLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_5a.hex_8c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsAmpleBaseLocalizationEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.KtwS PositivityTheory.HtPt.KtwS.SectionsOverLocalization
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}

theorem PositivityTheory.HtPt.KtwS.SectionsOverLocalization.exists_inv_of_span_eq (Q : Kleiman.LineBundle S x) {m : ℕ} (h : Fin m → Ω)
    {i : Fin (N + 1)} (hi : x i ≠ 0)
    (hgen : Submodule.span (Kleiman.chartRing S x (Kleiman.singleChart hi)) (Set.range h) =
      Q.sub (Kleiman.singleChart hi)) :
    ∃ w : Fin m → Ω, (∀ a b, h a * w b ∈ Kleiman.chartRing S x (Kleiman.singleChart hi)) ∧
      ∑ b, h b * w b = 1 := by sorry

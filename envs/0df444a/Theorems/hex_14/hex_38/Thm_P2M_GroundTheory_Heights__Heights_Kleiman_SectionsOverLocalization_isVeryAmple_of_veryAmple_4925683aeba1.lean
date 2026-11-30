-- Prove2me | Theorems.hex_14.hex_38.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isVeryAmple_of_veryAmple_4925683aeba1
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isVeryAmple_of_veryAmple_4925683aeba1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:34:52.530824+00:00
-- url     : https://prove2.me/theorems/1438b09f-78b0-5eb2-b300-ae788a5bc8ef
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Very Ample of very Ample 4925683aeba1: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Very Ample of
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Very Ample of very Ample 4925683aeba1 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Very Ample of very Ample 4925683aeba1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L733-L755
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L733-L755

import Mathlib
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_e2.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosedLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_fd.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsAmpleBaseLocalizationEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isVeryAmple_of_veryAmple_4925683aeba1 (Q : Kleiman.LineBundle S x) (n : ℤ) {m : ℕ} (s : Fin m → Ω)
    (hgen : IsGraphGen Q n s) (hx : ∃ i, x i ≠ 0)
    (hV : IndefiniteRowSideFullHecke.Kleiman2.VeryAmple S (graphVec x s) (graphDeg n)) : Kleiman.IsVeryAmple Q.toSubSystem := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«isVeryAmple_of_veryAmple» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isVeryAmple_of_veryAmple_4925683aeba1

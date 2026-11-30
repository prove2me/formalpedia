-- Prove2me | Theorems.hex_14.hex_69.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_oneBlock_eq_adjoin_d9f5ea381584
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_oneBlock_eq_adjoin_d9f5ea381584
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:20:44.027314+00:00
-- url     : https://prove2.me/theorems/14696c69-6b9d-5316-aca5-7f00b6f81a4d
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Ring Over one Block eq adjoin d9f5ea381584: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Ri
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Ring Over one Block eq adjoin d9f5ea381584 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Ring Over one Block eq adjoin d9f5ea381584 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L208-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L208-L217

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
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_oneBlock_eq_adjoin_d9f5ea381584 {n : ℕ} (h : Fin n → Ω) (c : Unit → Fin n) :
    chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock h) c = Algebra.adjoin S (Set.range fun b => h b / h (c ())) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«chartRingOver_oneBlock_eq_adjoin» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_oneBlock_eq_adjoin_d9f5ea381584

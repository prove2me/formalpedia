-- Prove2me | Theorems.hex_41.hex_46.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_ampleBase_localization_eq_5e3c9bc0adc1
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_ampleBase_localization_eq_5e3c9bc0adc1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:33:32.500684+00:00
-- url     : https://prove2.me/theorems/4146a45f-d63d-5919-9537-84b136b7b6e9
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists ample Base localization eq 5e3c9bc0adc1: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists amp
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists ample Base localization eq 5e3c9bc0adc1 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists ample Base localization eq 5e3c9bc0adc1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L253-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L253-L326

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_ampleBase_localization_eq_5e3c9bc0adc1 (Q : Kleiman.LineBundle S x) {r : ℕ} {h : Fin (r + 1) → Ω}
    (hva : Kleiman.IsVeryAmpleBy Q.toSubSystem h) {i : Fin (N + 1)} (hi : x i ≠ 0) (A : Subalgebra S Ω)
    (hA : A = Kleiman.chartRing S x (Kleiman.singleChart hi)) (p : Ideal A) [hp : p.IsPrime] :
    ∃ l, h l ≠ 0 ∧ ∃ q : Ideal (chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock h) (fun _ => l)), q.IsPrime ∧
      IndefiniteRowSideFullHecke.Kleiman2.locIn _ q = IndefiniteRowSideFullHecke.Kleiman2.locIn A p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«exists_ampleBase_localization_eq» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_ampleBase_localization_eq_5e3c9bc0adc1

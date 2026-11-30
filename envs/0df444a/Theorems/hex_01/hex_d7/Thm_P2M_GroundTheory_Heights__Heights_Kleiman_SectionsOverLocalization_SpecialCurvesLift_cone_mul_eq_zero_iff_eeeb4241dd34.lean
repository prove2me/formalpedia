-- Prove2me | Theorems.hex_01.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesLift_cone_mul_eq_zero_iff_eeeb4241dd34
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesLift_cone_mul_eq_zero_iff_eeeb4241dd34
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:13:39.934066+00:00
-- url     : https://prove2.me/theorems/01d7fd92-0e2a-5e78-9868-b7cb2493f83a
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Special Curves Lift cone mul eq zero iff eeeb4241dd34: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Spe
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Special Curves Lift cone mul eq zero iff eeeb4241dd34 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Special Curves Lift cone mul eq zero iff eeeb4241dd34 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSpecialCurvesLift.lean#L53-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSpecialCurvesLift.lean#L53-L77

import Mathlib
import Definitions.hex_40.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastAlt
import Definitions.hex_d3.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemMIdealOverIff
import Definitions.hex_b1.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinRestrictionPoints
import Definitions.hex_ae.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationPoint
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_63.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSpecialCurvesLift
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver)
open IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts ResField)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SpecialCurvesLift

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesLift_cone_mul_eq_zero_iff_eeeb4241dd34 {S : Type*} [CommRing S] {L : Type*} [Field L] [Algebra S L] {N : ℕ}
    (v : Fin (N + 1) → L) {t : L} (ht : t ≠ 0) (g : Kleiman.Poly S N) :
    Kleiman.cone (S := S) (fun i => v i * t) g = 0 ↔ Kleiman.cone (S := S) v g = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«SpecialCurvesLift».«cone_mul_eq_zero_iff» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesLift_cone_mul_eq_zero_iff_eeeb4241dd34

-- Prove2me | Theorems.hex_44.hex_97.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BaseTwistSecs_chartRingOver_oneBlock_eq_8da643562cef
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BaseTwistSecs_chartRingOver_oneBlock_eq_8da643562cef
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:27:23.355224+00:00
-- url     : https://prove2.me/theorems/4497cb6f-b78a-5ad3-94f4-d8f72f7327f5
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Base Twist Secs chart Ring Over one Block eq 8da643562cef: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Base Twist Secs chart Ring Over one Block eq 8da643562cef construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Base Twist Secs chart Ring Over one Block eq 8da643562cef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEq.lean#L41-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEq.lean#L41-L50

import Mathlib
import Definitions.hex_6b.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisRest
import Definitions.hex_7e.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ZpowMemSubringOfInvMem
import Definitions.hex_dc.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEq
import Theorems.hex_0d.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_oneBlock_eq_d84b65246377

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
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.BaseTwistSecs
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BaseTwistSecs_chartRingOver_oneBlock_eq_8da643562cef {κ : Type} (x : κ → Ω) (c : Unit → κ) :
    chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) c = Algebra.adjoin S (Set.range fun i => x i / x (c ())) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«BaseTwistSecs».«chartRingOver_oneBlock_eq» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BaseTwistSecs_chartRingOver_oneBlock_eq_8da643562cef

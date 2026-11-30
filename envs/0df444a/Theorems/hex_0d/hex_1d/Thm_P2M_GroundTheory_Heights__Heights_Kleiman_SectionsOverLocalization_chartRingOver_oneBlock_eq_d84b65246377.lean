-- Prove2me | Theorems.hex_0d.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_oneBlock_eq_d84b65246377
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_oneBlock_eq_d84b65246377
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:03:07.326319+00:00
-- url     : https://prove2.me/theorems/0d1d8394-563f-55b2-8e37-72ac96e5cc98
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Ring Over one Block eq d84b65246377: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Ring Over
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Ring Over one Block eq d84b65246377 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Ring Over one Block eq d84b65246377 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqAlt.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqAlt.lean#L29-L38

import Mathlib
import Definitions.hex_d8.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemClosureOfMemChartRing
import Definitions.hex_2d.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PHilbertPositive
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_87.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PCutRegular
import Definitions.hex_de.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqAlt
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver secOver secMOver)
noncomputable section
variable {F : Type} [Field F] {Ω : Type} [Field Ω] [Algebra F Ω]
variable {κ : Type} [Fintype κ]
omit [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_oneBlock_eq_d84b65246377 (x : κ → Ω) (c : Unit → κ) :
    chartRingOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) c = Algebra.adjoin F (Set.range fun i => x i / x (c ())) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«chartRingOver_oneBlock_eq» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_oneBlock_eq_d84b65246377

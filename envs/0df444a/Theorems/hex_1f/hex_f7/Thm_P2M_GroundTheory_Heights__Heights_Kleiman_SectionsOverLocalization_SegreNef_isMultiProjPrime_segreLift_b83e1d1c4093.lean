-- Prove2me | Theorems.hex_1f.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNef_isMultiProjPrime_segreLift_b83e1d1c4093
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNef_isMultiProjPrime_segreLift_b83e1d1c4093
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:33:04.021273+00:00
-- url     : https://prove2.me/theorems/1ff709b9-dc29-51cd-8b78-df339d15c66a
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Nef is Multi Proj Prime segre Lift b83e1d1c4093: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Seg
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Nef is Multi Proj Prime segre Lift b83e1d1c4093 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Nef is Multi Proj Prime segre Lift b83e1d1c4093 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsMultiProjPrimeSegreLift.lean#L74-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsMultiProjPrimeSegreLift.lean#L74-L78

import Mathlib
import Definitions.hex_af.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailFurther
import Definitions.hex_ae.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideRest
import Definitions.hex_a3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailExtra
import Definitions.hex_b1.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreFibresNef
import Definitions.hex_e6.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreInclWeightedHomogeneousComponent
import Definitions.hex_ce.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftMapMap
import Definitions.hex_a5.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PModelGenericPoint
import Definitions.hex_25.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeSegreLift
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
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiProjPrime intNum)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNef
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNef_isMultiProjPrime_segreLift_b83e1d1c4093 (W : Ideal (MRing ι F)) (hW : IsMultiProjPrime W) :
    IsMultiProjPrime (segreLift ι F W) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«SegreNef».«isMultiProjPrime_segreLift» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNef_isMultiProjPrime_segreLift_b83e1d1c4093

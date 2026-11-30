-- Prove2me | Theorems.hex_28.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNef_comap_segreLift_66f73138d3d1
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNef_comap_segreLift_66f73138d3d1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:33:01.222184+00:00
-- url     : https://prove2.me/theorems/284fe483-b8c1-5595-873d-2006a9a4075b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Nef comap segre Lift 66f73138d3d1: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Nef comap s
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Nef comap segre Lift 66f73138d3d1 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Nef comap segre Lift 66f73138d3d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsMultiProjPrimeSegreLift.lean#L32-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsMultiProjPrimeSegreLift.lean#L32-L44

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNef_comap_segreLift_66f73138d3d1 (W : Ideal (MRing ι F)) : (segreLift ι F W).comap (segreIncl ι F) = W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«SegreNef».«comap_segreLift» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNef_comap_segreLift_66f73138d3d1

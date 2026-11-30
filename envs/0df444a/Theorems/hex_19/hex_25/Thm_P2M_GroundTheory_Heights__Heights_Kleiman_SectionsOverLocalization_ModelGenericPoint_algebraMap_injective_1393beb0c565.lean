-- Prove2me | Theorems.hex_19.hex_25.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelGenericPoint_algebraMap_injective_1393beb0c565
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelGenericPoint_algebraMap_injective_1393beb0c565
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:32:11.967068+00:00
-- url     : https://prove2.me/theorems/19256dbe-8923-51fa-9226-7e866180af17
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Generic Point algebra Map injective 1393beb0c565: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Mo
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Generic Point algebra Map injective 1393beb0c565 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Generic Point algebra Map injective 1393beb0c565 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PModelGenericPoint.lean#L58-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PModelGenericPoint.lean#L58-L71

import Mathlib
import Definitions.hex_33.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreSide
import Definitions.hex_d1.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeMIdealOverGraph
import Definitions.hex_a5.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PModelGenericPoint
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.ModelGenericPoint
variable {O : Type} [CommRing O] {K : Type} {ι : K → Type} (P : Ideal (NumbersDVR.MRing ι O))

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelGenericPoint_algebraMap_injective_1393beb0c565 (h : P.comap (C : O →+* NumbersDVR.MRing ι O) = ⊥) :
    Function.Injective (algebraMap O (FractionRing (NumbersDVR.MRing ι O ⧸ P))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«ModelGenericPoint».«algebraMap_injective» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelGenericPoint_algebraMap_injective_1393beb0c565

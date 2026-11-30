-- Prove2me | Theorems.hex_1b.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ChernClassOnFlagPair_fieldNum_spec_c6d6ad42a682
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_ChernClassOnFlagPair_fieldNum_spec_c6d6ad42a682
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:05:56.747823+00:00
-- url     : https://prove2.me/theorems/1b7a928a-eeb3-5beb-9d73-5b9633365667
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Chern Class On Flag Pair field Num spec c6d6ad42a682: P2 M Ground Theory Heights  Heights Numbers DVR Chern Class On Flag Pair field Num spec c6d6ad42a6
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Chern Class On Flag Pair field Num spec c6d6ad42a682 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Chern Class On Flag Pair field Num spec c6d6ad42a682 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinCkOnFlagPair.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinCkOnFlagPair.lean#L24-L28

import Mathlib
import Definitions.hex_56.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Inhabit
import Definitions.hex_e7.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsTerTer
import Definitions.hex_a7.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsTerFurther
import Definitions.hex_3a.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitBis
import Definitions.hex_df.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitAlt
import Definitions.hex_60.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitMore
import Definitions.hex_44.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitFurther
import Definitions.hex_91.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisTer
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_0a.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyBridgeFull
import Definitions.hex_0c.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinCkOnFlagPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle)
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IFamily IsFieldIntersection)
open IndefiniteRowSideFullHecke.NumbersDVR.Bundles (ptIdx ptCoord)
open GroundTheory.Heights₂.Heights.NumbersDVR.ChernClassOnFlagPair

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_ChernClassOnFlagPair_fieldNum_spec_c6d6ad42a682 (F : Type) [Field F] {K : Type} [Fintype K] (κ : K → Type) [∀ k, Fintype (κ k)] :
    IsFieldIntersection (IndefiniteRowSideFullHecke.NumbersDVR.Bundles.fieldNum F κ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«ChernClassOnFlagPair».«fieldNum_spec» := P2M_GroundTheory_Heights__Heights_NumbersDVR_ChernClassOnFlagPair_fieldNum_spec_c6d6ad42a682

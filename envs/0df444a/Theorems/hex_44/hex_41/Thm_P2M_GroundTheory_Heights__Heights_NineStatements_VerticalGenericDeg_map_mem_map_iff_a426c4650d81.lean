-- Prove2me | Theorems.hex_44.hex_41.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_VerticalGenericDeg_map_mem_map_iff_a426c4650d81
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_VerticalGenericDeg_map_mem_map_iff_a426c4650d81
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:48:38.351709+00:00
-- url     : https://prove2.me/theorems/444147a8-5e9c-450d-a110-a9ac2aa1d742
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Vertical Generic Deg map mem map iff a426c4650d81: P2 M Ground Theory Heights  Heights Nine Statements Vertical Generic Deg map mem map iff a426c465
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Vertical Generic Deg map mem map iff a426c4650d81 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Vertical Generic Deg map mem map iff a426c4650d81 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PVerticalGenericDeg.lean#L22-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PVerticalGenericDeg.lean#L22-L44

import Mathlib
import Definitions.hex_c5.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StatementsVerticalGeneric
import Definitions.hex_69.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsLinearIndependentOfGenerates
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Definitions.hex_53.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PRepresentative
import Definitions.hex_3b.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PIntNumRatSection
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_33.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PVerticalGenericDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights.LowerBoundFree
  GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.NineStatements.VerticalGenericDeg
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {K : Type} {ι : K → Type}

theorem P2M_GroundTheory_Heights__Heights_NineStatements_VerticalGenericDeg_map_mem_map_iff_a426c4650d81 {W : Ideal (MRing ι)} (hW : W.IsPrime) (hh : IsHorizontal W) (x : MRing ι) :
    MvPolynomial.map (Int.castRingHom ℚ) x ∈ W.map (MvPolynomial.map (Int.castRingHom ℚ)) ↔ x ∈ W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«VerticalGenericDeg».«map_mem_map_iff» := P2M_GroundTheory_Heights__Heights_NineStatements_VerticalGenericDeg_map_mem_map_iff_a426c4650d81

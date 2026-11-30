-- Prove2me | Theorems.hex_41.hex_86.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_VerticalGenericDeg_isMultiHomog_map_08138e8dc9db
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_VerticalGenericDeg_isMultiHomog_map_08138e8dc9db
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:45:18.883471+00:00
-- url     : https://prove2.me/theorems/4186b83e-9582-5ab3-88ff-e10bcf279ab6
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Vertical Generic Deg is Multi Homog map 08138e8dc9db: P2 M Ground Theory Heights  Heights Nine Statements Vertical Generic Deg is Multi Homog map 08
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Vertical Generic Deg is Multi Homog map 08138e8dc9db construction uses the P2 M Ground Theory Heights  Heights Nine Statements Vertical Generic Deg is Multi Homog map 08138e8dc9db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PVerticalGenericDeg.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PVerticalGenericDeg.lean#L46-L52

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

theorem P2M_GroundTheory_Heights__Heights_NineStatements_VerticalGenericDeg_isMultiHomog_map_08138e8dc9db [DecidableEq K] {x : MRing ι} {e : K → ℕ} (h : NumbersDVR.IsMultiHomog x e) :
    NumbersDVR.IsMultiHomog (MvPolynomial.map (Int.castRingHom ℚ) x) e := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«VerticalGenericDeg».«isMultiHomog_map» := P2M_GroundTheory_Heights__Heights_NineStatements_VerticalGenericDeg_isMultiHomog_map_08138e8dc9db

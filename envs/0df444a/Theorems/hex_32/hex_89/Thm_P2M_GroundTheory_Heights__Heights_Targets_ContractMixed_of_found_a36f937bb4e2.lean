-- Prove2me | Theorems.hex_32.hex_89.Thm_P2M_GroundTheory_Heights__Heights_Targets_ContractMixed_of_found_a36f937bb4e2
-- name    : P2M_GroundTheory_Heights__Heights_Targets_ContractMixed_of_found_a36f937bb4e2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:03:37.543942+00:00
-- url     : https://prove2.me/theorems/32897bed-82be-4171-849e-1d2221e60afd
-- title:
--   P2 M Ground Theory Heights  Heights Targets Contract Mixed of found a36f937bb4e2: P2 M Ground Theory Heights  Heights Targets Contract Mixed of found a36f937bb4e2
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Contract Mixed of found a36f937bb4e2 construction uses the P2 M Ground Theory Heights  Heights Targets Contract Mixed of found a36f937bb4e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/ContractMixed.lean#L152-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/ContractMixed.lean#L152-L154

import Mathlib
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
import Definitions.hex_eb.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_TableDegreeThreeBase
import Definitions.hex_a9.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsPFIntZero
import Definitions.hex_7d.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsPFVert
import Definitions.hex_18.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ContractMixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.Inter
open GroundTheory.Heights₂.Heights.Targets.ContractMixed
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_ContractMixed_of_found_a36f937bb4e2 (hIm : ImageArithStatement) (hF : pointForm_holds.Statement) (hV : ProjectivePointVertical.Statement)
    (hInt : PFIntZero.Statement) (hVert : PFVert.Statement) : ReciprocityTheory.ChartRestriction.G.AI.I4.ContractMixedStatement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«ContractMixed».«of_found» := P2M_GroundTheory_Heights__Heights_Targets_ContractMixed_of_found_a36f937bb4e2

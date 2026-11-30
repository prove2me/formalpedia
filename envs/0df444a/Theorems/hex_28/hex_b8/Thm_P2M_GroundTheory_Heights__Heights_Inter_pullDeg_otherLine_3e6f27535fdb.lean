-- Prove2me | Theorems.hex_28.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_Inter_pullDeg_otherLine_3e6f27535fdb
-- name    : P2M_GroundTheory_Heights__Heights_Inter_pullDeg_otherLine_3e6f27535fdb
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T23:57:38.432018+00:00
-- url     : https://prove2.me/theorems/28b89058-ad76-4892-8c66-a355a4dad5ba
-- title:
--   P2 M Ground Theory Heights  Heights Inter pull Deg other Line 3e6f27535fdb: P2 M Ground Theory Heights  Heights Inter pull Deg other Line 3e6f27535fdb
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter pull Deg other Line 3e6f27535fdb construction uses the P2 M Ground Theory Heights  Heights Inter pull Deg other Line 3e6f27535fdb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/StatementsAntisym.lean#L772-L775
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/StatementsAntisym.lean#L772-L775

import Mathlib
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
import Definitions.hex_f4.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsArith
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial Matrix ComplexOrder ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
attribute [instance] ProjectiveLineBundle.fieldΩ ProjectiveLineBundle.finι ProjectiveLineBundle.finν ProjectiveLineBundle.finκ ProjectiveLineBundle.acgE ProjectiveLineBundle.modE
  ProjectiveLineBundle.fieldΦ ProjectiveLineBundle.algΦ

theorem P2M_GroundTheory_Heights__Heights_Inter_pullDeg_otherLine_3e6f27535fdb (j : Fin 2) (c : T.YBlk → ℤ) : I1.pullDeg (diagonalBlockIndex j) c (otherLine j) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«pullDeg_otherLine» := P2M_GroundTheory_Heights__Heights_Inter_pullDeg_otherLine_3e6f27535fdb

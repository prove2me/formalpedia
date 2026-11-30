-- Prove2me | Theorems.hex_0f.hex_5f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Out_CubePf_comp_pzero__45013db932d5
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_Out_CubePf_comp_pzero__45013db932d5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T05:56:01.847686+00:00
-- url     : https://prove2.me/theorems/0f5fa0d6-af0e-5409-9ff3-c1ef1310c9a3
-- title:
--   P2 M Reciprocity Theory Chart Restriction G Out Cube Pf comp pzero  45013db932d5: P2 M Reciprocity Theory Chart Restriction G Out Cube Pf comp pzero  45013db932d5
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G Out Cube Pf comp pzero  45013db932d5 construction uses the P2 M Reciprocity Theory Chart Restriction G Out Cube Pf comp pzero  45013db932d5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ExtensionDescent/ChartPullbacks/CubePullbacks/CubeMapOfThirdFaceEqPushPtLift.lean#L106-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ExtensionDescent/ChartPullbacks/CubePullbacks/CubeMapOfThirdFaceEqPushPtLift.lean#L106-L110

import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_ec.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegProd
import Definitions.hex_a8.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubeMapOfThirdFaceEqPushPtLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Out.CubePf
open Semi
variable {S S' : Scheme.{0}} {G' : Over S'} {G : Over S} [GrpObj G'] [IsCommMonObj G'] [GrpObj G]
  [IsCommMonObj G] (m : CubeMap G' G)

theorem P2M_ReciprocityTheory_ChartRestriction_G_Out_CubePf_comp_pzero__45013db932d5 {S₀ : Scheme.{0}} (H : Over S₀) [GrpObj H] {T T' : Over S₀} (L : T' ⟶ T) :
    L ≫ pzero H T = pzero H T' := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«Out».«CubePf».«comp_pzero'» := P2M_ReciprocityTheory_ChartRestriction_G_Out_CubePf_comp_pzero__45013db932d5

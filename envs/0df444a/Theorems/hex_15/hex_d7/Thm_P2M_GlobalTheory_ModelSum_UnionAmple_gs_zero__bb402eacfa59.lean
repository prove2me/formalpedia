-- Prove2me | Theorems.hex_15.hex_d7.Thm_P2M_GlobalTheory_ModelSum_UnionAmple_gs_zero__bb402eacfa59
-- name    : P2M_GlobalTheory_ModelSum_UnionAmple_gs_zero__bb402eacfa59
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:06:27.341882+00:00
-- url     : https://prove2.me/theorems/15d7c510-2669-5b0c-bc76-01d7b337bc4e
-- title:
--   P2 M Global Theory Model Sum Union Ample gs zero  bb402eacfa59: P2 M Global Theory Model Sum Union Ample gs zero  bb402eacfa59
-- statement:
--   The P2 M Global Theory Model Sum Union Ample gs zero  bb402eacfa59 construction uses the P2 M Global Theory Model Sum Union Ample gs zero  bb402eacfa59 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsAmpleCechLineBundleDisjointUnionPushforward.lean#L99-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsAmpleCechLineBundleDisjointUnionPushforward.lean#L99-L102

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_1a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasFramesOfAmpFrames
import Definitions.hex_92.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAmpleCechLineBundleDisjointUnionPushforward
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.ModelSum
noncomputable section
open GlobalTheory GlobalTheory.ModelSum GlobalTheory.ModelSum.UnionAmple
variable {Z Z' : Scheme.{0}}
variable {f : Z' ⟶ Z} {A : LB Z'} {C : LB Z} {e : A.ι → C.ι}

theorem P2M_GlobalTheory_ModelSum_UnionAmple_gs_zero__bb402eacfa59 {X Y : Scheme.{0}} (r : Y ⟶ X) (z : Y) (U : X.Opens) : gs r z U 0 = 0 := by sorry

alias «GlobalTheory».«ModelSum».«UnionAmple».«gs_zero'» := P2M_GlobalTheory_ModelSum_UnionAmple_gs_zero__bb402eacfa59

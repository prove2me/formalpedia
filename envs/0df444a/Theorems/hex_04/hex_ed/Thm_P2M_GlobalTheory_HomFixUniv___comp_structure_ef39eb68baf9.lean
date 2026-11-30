-- Prove2me | Theorems.hex_04.hex_ed.Thm_P2M_GlobalTheory_HomFixUniv___comp_structure_ef39eb68baf9
-- name    : P2M_GlobalTheory_HomFixUniv___comp_structure_ef39eb68baf9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:13:36.066869+00:00
-- url     : https://prove2.me/theorems/04ed68f0-b920-5302-885a-e30cfcbe55f2
-- title:
--   P2 M Global Theory Hom Fix Univ   comp structure ef39eb68baf9: P2 M Global Theory Hom Fix Univ   comp structure ef39eb68baf9
-- statement:
--   The P2 M Global Theory Hom Fix Univ   comp structure ef39eb68baf9 construction uses the P2 M Global Theory Hom Fix Univ   comp structure ef39eb68baf9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrpHomOfProportionalGeneratingCombinations.lean#L87-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrpHomOfProportionalGeneratingCombinations.lean#L87-L88

import Mathlib
import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordComp
import Definitions.hex_40.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfPullbackSectionsProportionalToCombinationsStatement
import Definitions.hex_91.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsEmbedOfBaseChangeStableBasisStatement
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_30.hex_c4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_PullGt
import Definitions.hex_d1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpHomOfProportionalGeneratingCombinations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
noncomputable section
open GlobalTheory GlobalTheory.HomFixUniv

theorem P2M_GlobalTheory_HomFixUniv___comp_structure_ef39eb68baf9 {Rg : Type} [CommRing Rg] (B : Over (Sp Rg)) : θ B ≫ fA B = B.hom := by sorry

alias «GlobalTheory».«HomFixUniv».«θ_comp_structure» := P2M_GlobalTheory_HomFixUniv___comp_structure_ef39eb68baf9

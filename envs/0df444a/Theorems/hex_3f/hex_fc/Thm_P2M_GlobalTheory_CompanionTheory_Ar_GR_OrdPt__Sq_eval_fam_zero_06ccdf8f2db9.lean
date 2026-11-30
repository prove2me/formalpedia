-- Prove2me | Theorems.hex_3f.hex_fc.Thm_P2M_GlobalTheory_CompanionTheory_Ar_GR_OrdPt__Sq_eval_fam_zero_06ccdf8f2db9
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_GR_OrdPt__Sq_eval_fam_zero_06ccdf8f2db9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:30:50.575653+00:00
-- url     : https://prove2.me/theorems/3ffcd4f6-1cb8-58eb-9140-0072c382067f
-- title:
--   P2 M Global Theory Companion Theory Ar GR Ord Pt  Sq eval fam zero 06ccdf8f2db9: P2 M Global Theory Companion Theory Ar GR Ord Pt  Sq eval fam zero 06ccdf8f2db9
-- statement:
--   The P2 M Global Theory Companion Theory Ar GR Ord Pt  Sq eval fam zero 06ccdf8f2db9 construction uses the P2 M Global Theory Companion Theory Ar GR Ord Pt  Sq eval fam zero 06ccdf8f2db9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PolarisedAbelianVarietyPTorsion.lean#L208-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PolarisedAbelianVarietyPTorsion.lean#L208-L260

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
import Definitions.hex_54.hex_23.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__QuotientByFiniteFlatStatement_f78b19e861f50157
import Definitions.hex_77.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__ZarhinStatement_5859ff56c184faee
import Definitions.hex_52.hex_a3.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateDatumStatement
import Definitions.hex_65.hex_aa.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_OrdinaryCurveStatement
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_63.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsLiftAddOfIsReducedEq
import Definitions.hex_3f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGrpObjPolarised
import Definitions.hex_e4.hex_fc.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisionPoints
import Definitions.hex_fd.hex_21.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PolarisedAbelianVarietyPTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.GR.OrdPt
open Polynomial
variable {k : Type} [Field k]

theorem P2M_GlobalTheory_CompanionTheory_Ar_GR_OrdPt__Sq_eval_fam_zero_06ccdf8f2db9 (p : ℕ) [Fact p.Prime] [CharP k p] {u i s : k} (hui : u * i = 1)
    (hs : s = u - i) (hs0 : s ≠ 0) (hb : u + i ≠ 0) :
    ((fam (0 : k)).ΨSq p).eval ((s⁻¹) ^ 2) = ((s⁻¹) ^ 2) ^ (p ^ 2 - p) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«GR».«OrdPt».«ΨSq_eval_fam_zero» := P2M_GlobalTheory_CompanionTheory_Ar_GR_OrdPt__Sq_eval_fam_zero_06ccdf8f2db9

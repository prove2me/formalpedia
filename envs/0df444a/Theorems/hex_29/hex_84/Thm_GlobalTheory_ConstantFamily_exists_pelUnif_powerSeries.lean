-- Prove2me | Theorems.hex_29.hex_84.Thm_GlobalTheory_ConstantFamily_exists_pelUnif_powerSeries
-- name    : GlobalTheory.ConstantFamily.exists_pelUnif_powerSeries
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:31:07.107484+00:00
-- url     : https://prove2.me/theorems/29841f61-62cf-573e-9726-85aafe560908
-- title:
--   Constant Family: exists pel Unif power Series
-- statement:
--   The Constant Family construction uses the exists pel Unif power Series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PowerSeriesDvrAdmissibleXIdeal.lean#L39-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PowerSeriesDvrAdmissibleXIdeal.lean#L39-L78

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_bf.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCoreOfIsAbelianScheme
import Definitions.hex_89.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPolAVGenericFibreOfTriple
import Definitions.hex_bc.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericPointMemModuliOfMeetsAbelianLocus
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_d4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecUnitClosedFibre
import Definitions.hex_46.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelGoodAtAllPrimesAndIdx
import Definitions.hex_84.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsComplexCmAbelianObjectStatement
import Definitions.hex_e2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHoldStatement
import Definitions.hex_ba.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPelUniformisationCompleteDvr
import Definitions.hex_33.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PowerSeriesDvrAdmissibleXIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.ConstantFamily

theorem GlobalTheory.ConstantFamily.exists_pelUnif_powerSeries :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H), 1 ≤ D.p + D.q → ∃ (t : SAB H (Sp (PowerSeries ℂ))) (P : PELUnif (IsLocalRing.maximalIdeal (PowerSeries ℂ)) t), P.TorsionIso ∧ P.A.g = Module.finrank ℚ E / 2 * (D.p + D.q) ∧ 0 < P.A.g ∧ GlobalTheory.LN.CDvr (PowerSeries ℂ) ∧ GlobalTheory.LN.PolAt t (Out.jK (PowerSeries ℂ)) ∧ GlobalTheory.LN.SplitOver t.G (IsLocalRing.maximalIdeal _) ∧ GlobalTheory.LN.ThetaNZ t.G t.PP.L ∧ GlobalTheory.LN.admitted (PowerSeries ℂ) (IsLocalRing.maximalIdeal _) := by sorry

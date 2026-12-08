-- Prove2me | Theorems.hex_0b.hex_30.Thm_GlobalTheory_ShFam_GeomComp_splitLat_all
-- name    : GlobalTheory.ShFam.GeomComp.splitLat_all
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T01:31:58.814347+00:00
-- url     : https://prove2.me/theorems/0b306622-6805-5b8f-9f14-b2aec27d829a
-- title:
--   Geom Comp: split Lat all
-- statement:
--   The Geom Comp construction uses the split Lat all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FnAlgClosedOfFixedPoints.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FnAlgClosedOfFixedPoints.lean#L42-L47

import Mathlib
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_56.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsometryOfConjSplit
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitLatOfOneOne
import Definitions.hex_e4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsComplexLinearOfPureTypes
import Definitions.hex_31.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianLatticeSignatureSplitOfDefinite
import Definitions.hex_3f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSplitPureTypePeriodOfSignatureSplit
import Definitions.hex_1a.hex_02.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PermutesPeriodSpacesIdOfFixesCmCurveTorsion
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoefficientFieldAlgClosedInFunctionFieldsOfPerio
import Definitions.hex_e9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModuliConsequenceOfAbelianSchemeLaws
import Definitions.hex_3d.hex_82.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FnAlgClosedOfFixedPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType
open scoped CategoryTheory.Obj
open GlobalTheory.CompRat (Curve wC wE IsSplit FixesCurve CurveOver SplitLat)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GeomComp
open GlobalTheory.AnyLevel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.ShFam.GeomComp.splitLat_all (h1 : ∃ D₁ : Datum H, D₁.p = 1 ∧ D₁.q = 0) (D : Datum H) : SplitLat D := by sorry

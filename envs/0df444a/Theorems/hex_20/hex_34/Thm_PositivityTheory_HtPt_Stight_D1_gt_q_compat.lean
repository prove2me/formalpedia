-- Prove2me | Theorems.hex_20.hex_34.Thm_PositivityTheory_HtPt_Stight_D1_gt_q_compat
-- name    : PositivityTheory.HtPt.Stight.D1.gt_q_compat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:02:50.108993+00:00
-- url     : https://prove2.me/theorems/20346f38-3089-5e46-a581-0f3c9610fc10
-- title:
--   D1: gt q compat
-- statement:
--   The D1 construction uses the gt q compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FinitePartExtensionCore.lean#L135-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FinitePartExtensionCore.lean#L135-L149

import Mathlib
import Definitions.hex_26.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegUnif
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_17.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionEmbeddingGeometricPoints
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_43.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowerMapLocallyQuasiFiniteStatement
import Definitions.hex_ed.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowerMapFlatSemiabelianStatement
import Definitions.hex_db.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThickeningGroupHomExtendsStatement
import Definitions.hex_9e.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SplitTorusExtensionTorsionStatement
import Definitions.hex_0d.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SurjectiveLeftOfFibre
import Definitions.hex_ac.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionGroupOpenImmersionLiftStatement
import Definitions.hex_97.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformizationThickeningCompatStatement
import Definitions.hex_ae.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointsOfTorsionKernelStatement
import Definitions.hex_05.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointsOfClosedSubgroupStatement
import Definitions.hex_e9.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteMapEqOfThickeningsEqStatement
import Definitions.hex_10.hex_11.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FinitePartExtensionCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Stight PositivityTheory.HtPt.Stight.D1

theorem PositivityTheory.HtPt.Stight.D1.gt_q_compat : ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (D : DegData R I) (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G) (e : ℕ), thickMap R I e G ≫ (U.gt (e + 1)).q.left = (U.gt e).q.left ≫ thickMap R I e D.toPre.P.A := by sorry

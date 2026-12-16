-- Prove2me | Theorems.hex_02.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_HT_TestPts_finrank_eq_rankAtStalk
-- name    : GlobalTheory.CompanionTheory.Ar.HT.TestPts.finrank_eq_rankAtStalk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:43:08.130519+00:00
-- url     : https://prove2.me/theorems/02862233-5633-57f2-b123-472eea8269c1
-- title:
--   Test Pts: finrank eq rank At Stalk
-- statement:
--   The Test Pts construction uses the finrank eq rank At Stalk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeTateChartIntegral.lean#L62-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeTateChartIntegral.lean#L62-L69

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_1d.hex_60.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HTChartExists
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Definitions.hex_ff.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateConstantDividesPSqStatement
import Definitions.hex_9c.hex_55.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CompleteIntegersPropertiesStatement
import Definitions.hex_49.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateChartAdicStatement
import Definitions.hex_a9.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IntegralPointCompleteValuedFieldStatement
import Definitions.hex_78.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TateIsoTorsionTowerStatement
import Definitions.hex_09.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionTowerWeilPairingStatement
import Definitions.hex_eb.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionEmbeddingBaseChangeStatement
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_bd.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelRankEqGeneric
import Definitions.hex_db.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelIsBaseChangeStatement
import Definitions.hex_fa.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveStatement
import Definitions.hex_df.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateChartIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.TestPts

theorem GlobalTheory.CompanionTheory.Ar.HT.TestPts.finrank_eq_rankAtStalk {A Q : Type} [CommRing A] [IsDomain A] [AddCommGroup Q] [Module A Q]
    [Module.Finite A Q] [Module.Projective A Q] (P : PrimeSpectrum A) :
    Module.finrank A Q = Module.rankAtStalk Q P := by sorry

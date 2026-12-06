-- Prove2me | Theorems.hex_31.hex_d4.Thm_GlobalTheory_FlatLine_Spread_Spreads_of_frOver
-- name    : GlobalTheory.FlatLine.Spread.Spreads.of_frOver
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:46:12.443581+00:00
-- url     : https://prove2.me/theorems/31d422e8-c007-5890-8d4f-e7b293405418
-- title:
--   Spreads: of fr Over
-- statement:
--   The Spreads construction uses the of fr Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFinsetIntegralOfDefinite.lean#L110-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFinsetIntegralOfDefinite.lean#L110-L127

import Mathlib
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_8a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenericFrameIntegralOffFinitelyManyFunctions
import Definitions.hex_01.hex_59.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsModelChartGenericPointComponent
import Definitions.hex_c2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsGlobalModelGoodLevelAllPrimes
import Definitions.hex_a4.hex_db.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralOfFramedPointOverIntegral
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Definitions.hex_79.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapsClosed
import Definitions.hex_f5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevel
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_23.hex_f1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFrLoc
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsetIntegralOfDefinite
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg GlobalTheory.Frames GlobalTheory.AllWt
noncomputable section
open GlobalTheory GlobalTheory.FlatLine GlobalTheory.FlatLine.Spread
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.FlatLine.Spread.Spreads.of_frOver {n : ℕ} (d : DeltaDat Xo c n) {R : Type} [Field R] [Algebra c.F R] [Algebra d.c₂.F R]
    (hc : ∀ a : c.F, algebraMap d.c₂.F R (d.eF a) = algebraMap c.F R a) {y : FrPt Xo c R}
    {y₂ : FrPt d.Xo₂ d.c₂ R} (h : Spreads y) (ho : FrOver d y₂ y) : Spreads y₂ := by sorry

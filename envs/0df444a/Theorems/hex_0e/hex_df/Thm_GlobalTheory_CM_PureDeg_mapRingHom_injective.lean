-- Prove2me | Theorems.hex_0e.hex_df.Thm_GlobalTheory_CM_PureDeg_mapRingHom_injective
-- name    : GlobalTheory.CM.PureDeg.mapRingHom_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:55:15.013189+00:00
-- url     : https://prove2.me/theorems/0edf4699-5e02-57dc-8eab-df02ef0db6bb
-- title:
--   Pure Deg: map Ring Hom injective
-- statement:
--   The Pure Deg construction uses the map Ring Hom injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/CmEigenLineDegreeFormula.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/CmEigenLineDegreeFormula.lean#L37-L42

import Mathlib
import Definitions.hex_fb.hex_eb.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ConclusionsAtIdentity
import Definitions.hex_63.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_DegreeLieLatticesCmTripleBaseChangeStatement
import Definitions.hex_f1.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmEllipticCurveIntegersWithPeriodStatement
import Definitions.hex_05.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTensorDecompositionPureTypeCmTripleStatement
import Definitions.hex_08.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TwoMulDegreeEigenLatticeTensorRankOneStatement
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_c0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EllPullExistsOAct
import Definitions.hex_bf.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyPolAVGenericFibreWithLieBasis
import Definitions.hex_1c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LinearIndependentOfIsLieBasis
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPullback
import Definitions.hex_5b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HasPeriodOfEllMap
import Definitions.hex_91.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueExtendRingOfIntegersHom
import Definitions.hex_02.hex_81.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HasTypeBaseChange
import Definitions.hex_ae.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmEigenLineDegreeFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.PureDeg

theorem GlobalTheory.CM.PureDeg.mapRingHom_injective {K K' : Type} [Field K] [Field K'] (j : K →+* K') :
    Function.Injective (RingOfIntegers.mapRingHom j) := by sorry

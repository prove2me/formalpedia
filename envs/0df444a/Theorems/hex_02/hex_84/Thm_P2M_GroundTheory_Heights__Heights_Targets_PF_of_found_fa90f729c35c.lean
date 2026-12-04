-- Prove2me | Theorems.hex_02.hex_84.Thm_P2M_GroundTheory_Heights__Heights_Targets_PF_of_found_fa90f729c35c
-- name    : P2M_GroundTheory_Heights__Heights_Targets_PF_of_found_fa90f729c35c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:26:32.777012+00:00
-- url     : https://prove2.me/theorems/02841a0a-320c-5b5b-88e2-c52fb0435637
-- title:
--   P2 M Ground Theory Heights  Heights Targets PF of found fa90f729c35c: P2 M Ground Theory Heights  Heights Targets PF of found fa90f729c35c
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets PF of found fa90f729c35c construction uses the P2 M Ground Theory Heights  Heights Targets PF of found fa90f729c35c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/Imports.lean#L37-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/Imports.lean#L37-L67

import Mathlib
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_37.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ArithVarZero
import Definitions.hex_7c.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PfAtZero
import Definitions.hex_18.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPFStep
import Definitions.hex_2a.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPFSecRed
import Definitions.hex_1a.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPFVert
import Definitions.hex_f4.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPFIntZero
import Definitions.hex_ce.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPFHoriz
import Definitions.hex_79.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPFFibreSum
import Definitions.hex_56.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPFFibreBij
import Definitions.hex_1b.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_EqZeroOfEventuallyEval
import Definitions.hex_77.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRatioAlgDep
import Definitions.hex_b4.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_LeviOfRealSmulRight
import Definitions.hex_6f.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_MixedDiscEqZeroOfMulVec
import Definitions.hex_ac.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiProjPrimeImageZ
import Definitions.hex_eb.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_TableDegreeThreeBase
import Definitions.hex_cf.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogRenameCoordPow
import Definitions.hex_fd.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PConsequences
import Definitions.hex_5a.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsHorizontalImageZIff
import Definitions.hex_f2.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsHorizontalImageZ
import Definitions.hex_81.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsAlt
import Definitions.hex_87.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsRest
import Definitions.hex_71.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartRankAdjoin
import Definitions.hex_00.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_QuotientMapImageZInjective
import Definitions.hex_81.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsIntegralLogNormRat
import Definitions.hex_ab.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PullWMemFibre
import Definitions.hex_34.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ExistsSheetPullW
import Definitions.hex_15.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.Inter

theorem P2M_GroundTheory_Heights__Heights_Targets_PF_of_found_fa90f729c35c
    (hInt : PtsIntegrableStatement) (hIm : ImageArithStatement) (hFD : FibreDimStatement)
    (hCM : ContractMixedStatement) (hCMF : ContractMixedFieldStatement)
    (hRes : ResExistsStatement)
    (hGeo : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)], GeoNumStatement ι)
    (hEU : ∀ (F : Type) [Field F] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)],
      ExistsUniqueStatement F ι)
    (hPC : ∀ (F : Type) [Field F] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
      (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)], ProjContractStatement F ι ι')
    (hPD : ∀ (F : Type) [Field F] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
      (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)], ProjDegStatement F ι ι')
    (hMult : ∀ (F : Type) [Field F] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)],
      ReciprocityTheory.ChartRestriction.G.AI.I1.MultilinStatement F ι)
    (hDivPush : ArithmeticIntersectionDivisorPushforward.Statement) (hPullPush : pullbackPushforward_holds.Statement)
    (hPullCount : PullbackDegreeCount.Statement) (hFDZ : FibreDimensionZero.Statement)
    (hVDA : VerticalDegreeAfterAdjoining.Statement) (hFM : PFFibreMult.Statement) :
    ReciprocityTheory.ChartRestriction.G.AI.I4.PFStatement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«PF».«of_found» := P2M_GroundTheory_Heights__Heights_Targets_PF_of_found_fa90f729c35c

-- Prove2me | Theorems.hex_01.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_NineEq_geomDeg_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.NineEq.geomDeg_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:23:46.361903+00:00
-- url     : https://prove2.me/theorems/01c62178-a827-5339-bc54-76a079f497e4
-- title:
--   Nine Eq: geom Deg eq
-- statement:
--   The Nine Eq construction uses the geom Deg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CuspClausesOfNineGeoU.lean#L50-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CuspClausesOfNineGeoU.lean#L50-L57

import Mathlib
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_f9.hex_6b.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_CuspMeanBound
import Definitions.hex_ea.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspWeightRegularisationsTiedStatement
import Definitions.hex_f1.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionSystemWeightLeftStatement
import Definitions.hex_b0.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DegreeOfIsIntersectionSystem
import Definitions.hex_9c.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DegreeGenericOfDegree
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_f5.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftSpread
import Definitions.hex_70.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenDegGeomDeg
import Definitions.hex_0b.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedProductNonneg
import Definitions.hex_d9.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedEffectiveSection
import Definitions.hex_ac.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefPlusAmpleDegree
import Definitions.hex_8f.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenDegAmple
import Definitions.hex_7b.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenericFibreVar
import Definitions.hex_2c.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMultiDegreePositive
import Definitions.hex_1c.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSegrePrime
import Definitions.hex_a3.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSegreHilb
import Definitions.hex_d2.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSegreDimGe
import Definitions.hex_3e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmIUnique
import Definitions.hex_37.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ArithVarZero
import Definitions.hex_0c.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ArithSystem
import Definitions.hex_62.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspClausesOfNineGeoU
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.NineEq
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel GlobalTheory.CompanionTheory.Ar.Small
open GroundTheory.Heights₂.Heights.LowerBoundFree (AmpleOnGenericFibre)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.NineEq.geomDeg_eq (hD : DegreeStatement) {W : Ideal (MRing ι)} {d : ℕ} (hW : IsArithVar W (d + 1))
    {A : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι} (hA : IsSmoothHerm A) : geomDeg W A d = genDeg W d A.a := by sorry

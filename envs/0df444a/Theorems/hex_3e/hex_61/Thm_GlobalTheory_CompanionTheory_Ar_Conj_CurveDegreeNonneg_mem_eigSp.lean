-- Prove2me | Theorems.hex_3e.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Conj_CurveDegreeNonneg_mem_eigSp
-- name    : GlobalTheory.CompanionTheory.Ar.Conj.CurveDegreeNonneg.mem_eigSp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:46:53.139152+00:00
-- url     : https://prove2.me/theorems/3e6176e0-83d5-540b-a786-11a351526e60
-- title:
--   Curve Degree Nonneg: mem eig Sp
-- statement:
--   The Curve Degree Nonneg construction uses the mem eig Sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/M2CurveEstablished.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/M2CurveEstablished.lean#L33-L36

import Mathlib
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_75.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubAndQuotientBundles
import Definitions.hex_0f.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DegreeInvariantLinearEquiv
import Definitions.hex_0a.hex_11.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenFlagSlopeBoundStatement
import Definitions.hex_ef.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveLieEigenDegreeStatement
import Definitions.hex_b1.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_M2CurveEstablished
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Conj.CurveDegreeNonneg
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj

theorem GlobalTheory.CompanionTheory.Ar.Conj.CurveDegreeNonneg.mem_eigSp {K V O : Type} [Field K] [AddCommGroup V] [Module K V] [CommRing O]
    (r : O →+* Module.End K V) (σ : O →+* K) (v : V) :
    v ∈ eigSp r σ ↔ ∀ a, r a v = σ a • v := by sorry

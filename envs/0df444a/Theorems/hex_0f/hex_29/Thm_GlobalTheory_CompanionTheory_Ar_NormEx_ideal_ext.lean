-- Prove2me | Theorems.hex_0f.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_NormEx_ideal_ext
-- name    : GlobalTheory.CompanionTheory.Ar.NormEx.ideal_ext
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:12:32.85557+00:00
-- url     : https://prove2.me/theorems/0f29d4e8-9233-4bff-b535-3186d80cc10b
-- title:
--   Norm Ex: ideal ext
-- statement:
--   The Norm Ex construction uses the ideal ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsNormalisation.lean#L49-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsNormalisation.lean#L49-L66

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_3f.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CentreSetDominatingPointStatement
import Definitions.hex_e5.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatesRegAtLocalStatement
import Definitions.hex_80.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralClosureFiniteStatement
import Definitions.hex_c2.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralClosureChartSpanStatement
import Definitions.hex_36.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueDominatingMapStatement
import Definitions.hex_23.hex_04.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinCoordsChartIntegralStatement
import Definitions.hex_f8.hex_85.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartPrimeExistsUniquePointStatement
import Definitions.hex_44.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModelNonemptyStatement
import Definitions.hex_10.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtChartLocalizationStatement
import Definitions.hex_a5.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralOverLocalizationScaledStatement
import Definitions.hex_4a.hex_90.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalSubringIntegralClosureMaxStatement
import Definitions.hex_96.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MaximalIdealMembershipOfLocalStatement
import Definitions.hex_b2.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeMemIffNotUnitLocalizationStatement
import Definitions.hex_b3.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionsTwoComponentsStatement
import Definitions.hex_dd.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartRingIntegralFractionStatement
import Definitions.hex_33.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartRingIntegralClosureFiniteStatement
import Definitions.hex_cc.hex_84.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatingModelChartCompatStatement
import Definitions.hex_61.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsNormalisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.NormEx

theorem GlobalTheory.CompanionTheory.Ar.NormEx.ideal_ext {o K : Type} [CommRing o] [Field K] [Algebra o K] (A : Subalgebra o K) (R : Subring K)
    (hAR : ∀ a ∈ A, a ∈ R) (hR : ∀ r ∈ R, ∃ u ∈ A, ∃ v ∈ A, v ≠ 0 ∧ v⁻¹ ∈ R ∧ r = u / v)
    (P₁ P₂ : Ideal (integralClosure R K).toSubring)
    (hag : ∀ t : (integralClosure R K).toSubring, IsIntegral A (t : K) → (t ∈ P₁ ↔ t ∈ P₂)) : P₁ = P₂ := by sorry

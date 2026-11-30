-- Prove2me | Theorems.hex_0e.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_NormEx_dom_of_eq
-- name    : GlobalTheory.CompanionTheory.Ar.NormEx.dom_of_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:10:43.0554+00:00
-- url     : https://prove2.me/theorems/0ea5c678-d3cc-449c-9c59-f0d19f651236
-- title:
--   Norm Ex: dom of eq
-- statement:
--   The Norm Ex construction uses the dom of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsNormalisation.lean#L159-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsNormalisation.lean#L159-L164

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
variable {o : Type} [CommRing o] {Ω : Type} [Field Ω] [Algebra o Ω] {κ : Type} [Finite κ] {x : κ → Ω}
  (M : PModel o x) (Ω' : Type) [Field Ω'] [Algebra Ω Ω'] [Algebra o Ω'] [IsScalarTower o Ω Ω']
  {κ' : Type} [Finite κ'] {y : κ' → Ω'} (M' : PModel o y) (f : M'.X ⟶ M.X) (e : κ → κ')
variable {M Ω' M' f}

theorem GlobalTheory.CompanionTheory.Ar.NormEx.dom_of_eq (hD : Dominates M'.ξ M.ξ f (algebraMap Ω Ω')) {p : Cpt M.ξ} {p' : Cpt M'.ξ} (h : f p'.1 = p.1) :
    (∀ a ∈ regAt M.ξ p, algebraMap Ω Ω' a ∈ regAt M'.ξ p') ∧
      ∀ a ∈ regAt M.ξ p, unitAt M'.ξ p' (algebraMap Ω Ω' a) → unitAt M.ξ p a := by sorry

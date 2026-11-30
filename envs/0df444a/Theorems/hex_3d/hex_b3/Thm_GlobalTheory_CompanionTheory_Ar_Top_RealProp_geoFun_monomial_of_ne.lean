-- Prove2me | Theorems.hex_3d.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_Top_RealProp_geoFun_monomial_of_ne
-- name    : GlobalTheory.CompanionTheory.Ar.Top.RealProp.geoFun_monomial_of_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:59:23.513024+00:00
-- url     : https://prove2.me/theorems/3db32cf6-e6fc-50be-ad5c-c1f87ddb3e36
-- title:
--   Real Prop: geo Fun monomial of ne
-- statement:
--   The Real Prop construction uses the geo Fun monomial of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RealTowerProportional.lean#L108-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RealTowerProportional.lean#L108-L110

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_83.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreeWeightFormula
import Definitions.hex_3a.hex_79.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PolarizationPolynomialCoeffBoundStatement
import Definitions.hex_74.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreeLinearFunctionalsStatement
import Definitions.hex_67.hex_38.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerGeometricAgreementStatement
import Definitions.hex_ed.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerProportional
import Theorems.hex_c8.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_degree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory.CompanionTheory.Ar.Top.RealProp

theorem GlobalTheory.CompanionTheory.Ar.Top.RealProp.geoFun_monomial_of_ne {Ψ : Type} [Fintype Ψ] {N : ℕ} (M : RootModel Ψ N) (m : Option (Ψ × Fin N) →₀ ℕ)
    (h : m.degree ≠ dimFl Ψ N) : M.geoFun (monomial m 1) = 0 := by sorry

-- Prove2me | Theorems.hex_39.hex_a8.Thm_PositivityTheory_UnitarySelfGeneration_ic_prod
-- name    : PositivityTheory.UnitarySelfGeneration.ic_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:55:55.481874+00:00
-- url     : https://prove2.me/theorems/39a8a05b-3642-59c3-963c-f77097468f52
-- title:
--   Unitary Self Generation: ic prod
-- statement:
--   The Unitary Self Generation construction uses the ic prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/IcLineIsoIff.lean#L137-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/IcLineIsoIff.lean#L137-L145

import Mathlib
import Definitions.hex_a0.hex_97.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_IAlgebra
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_fc.hex_60.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_IcLineIsoIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (IsPullHerm imageZ blockFnField)
open PositivityTheory PositivityTheory.UnitarySelfGeneration
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem PositivityTheory.UnitarySelfGeneration.ic_prod {P : Ideal (MRing ι)} {Xo : Set ((Σ k, ι k) → ℂ)} (hP : IsMultiProjPrime P) {J : Type}
    (s : Finset J) (d : J → K → ℤ) (r : J → ((Σ k, ι k) → ℂ) → ℝ) (h : ∀ j, IcGood P Xo (d j) (r j)) :
    IcGood P Xo (∑ j ∈ s, d j) (∏ j ∈ s, r j) := by sorry

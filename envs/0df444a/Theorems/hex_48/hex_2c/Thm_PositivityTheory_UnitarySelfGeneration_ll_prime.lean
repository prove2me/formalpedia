-- Prove2me | Theorems.hex_48.hex_2c.Thm_PositivityTheory_UnitarySelfGeneration_ll_prime
-- name    : PositivityTheory.UnitarySelfGeneration.ll_prime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:52:26.4274+00:00
-- url     : https://prove2.me/theorems/482c0063-9195-44ec-8066-1624a868be38
-- title:
--   Unitary Self Generation: ll prime
-- statement:
--   The Unitary Self Generation construction uses the ll prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/LLineiso.lean#L176-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/LLineiso.lean#L176-L207

import Mathlib
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_a4.hex_68.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LLineiso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open PositivityTheory PositivityTheory.UnitarySelfGeneration
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem PositivityTheory.UnitarySelfGeneration.ll_prime (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hy : ∀ k, y ⟨k, c k⟩ ≠ 0) {W : Ideal (MRing ι)}
    (hW : W.IsPrime) (hPW : mCoordIdeal y ≤ W) (hc : ∀ k, (X ⟨k, c k⟩ : MRing ι) ∉ W) :
    ∃ I : Ideal (Algebra.adjoin ℤ
      (Set.range fun j : (k : K) → ι k => (∏ k, y ⟨k, j k⟩) / ∏ k, y ⟨k, c k⟩)), I.IsPrime ∧
      ∀ s, s ∉ I → ∃ F α, LlRep y c s.1 F α ∧ F ∉ W := by sorry

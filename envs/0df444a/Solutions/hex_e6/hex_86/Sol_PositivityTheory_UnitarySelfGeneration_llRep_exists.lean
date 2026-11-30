-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.llRep_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:34:09.117656+00:00
-- url     : https://prove2.me/submissions/ef795219-596a-4b55-89bd-efdc183bd854

import Mathlib
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_a4.hex_68.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LLineiso
import Theorems.hex_f3.hex_10.Thm_PositivityTheory_UnitarySelfGeneration_ll_C
import Theorems.hex_16.hex_15.Thm_PositivityTheory_UnitarySelfGeneration_ll_mon
import Theorems.hex_67.hex_8e.Thm_PositivityTheory_UnitarySelfGeneration_ll_aeval_mon
import Theorems.hex_4b.hex_68.Thm_PositivityTheory_UnitarySelfGeneration_llRep_add
import Theorems.hex_d9.hex_d8.Thm_PositivityTheory_UnitarySelfGeneration_llRep_mul
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul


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
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (s : Ω)
    (hs : s ∈ Algebra.adjoin ℤ (Set.range fun j : (k : K) → ι k => (∏ k, y ⟨k, j k⟩) / ∏ k, y ⟨k, c k⟩)) :
    ∃ F α, LlRep y c s F α := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    refine ⟨llMon j 1, 1, ll_mon j 1, ?_⟩
    have : ∏ k, y ⟨k, c k⟩ ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hc k
    simp only [ll_aeval_mon, Pi.one_apply, pow_one]
    field_simp
  | algebraMap r => exact ⟨C r, 0, ll_C r, by simp [llMon]⟩
  | add x y _ _ hx hy =>
    obtain ⟨F, α, h⟩ := hx
    obtain ⟨G, β, h'⟩ := hy
    exact ⟨_, _, llRep_add h h'⟩
  | mul x y _ _ hx hy =>
    obtain ⟨F, α, h⟩ := hx
    obtain ⟨G, β, h'⟩ := hy
    exact ⟨_, _, llRep_mul h h'⟩
end PositivityTheory.UnitarySelfGeneration

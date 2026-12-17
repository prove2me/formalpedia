-- Prove2me | Theorems.hex_0a.hex_ce.Thm_PositivityTheory_UnitarySelfGeneration_UnitProductCombination_sum_eq
-- name    : PositivityTheory.UnitarySelfGeneration.UnitProductCombination.sum_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:02:37.947367+00:00
-- url     : https://prove2.me/theorems/0ace94c1-3d19-5d00-9936-775b3975d189
-- title:
--   Unit Product Combination: sum eq
-- statement:
--   The Unit Product Combination construction uses the sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/MulEqOneOfComb.lean#L25-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/MulEqOneOfComb.lean#L25-L39

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_23.hex_24.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XXgzHeightRVolUpModelNef
import Definitions.hex_0a.hex_c2.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_MulEqOneOfComb
import Theorems.hex_a1.hex_b4.Thm_GlobalTheory_OneBasis_ShortSum_sum_eq
import Theorems.hex_51.hex_9a.Thm_GlobalTheory_ShortValueCompare_sum_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ZH GlobalTheory.ZH.RatModel GlobalTheory.CompHt
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.UnitProductCombination

theorem PositivityTheory.UnitarySelfGeneration.UnitProductCombination.sum_eq {K : Type} [Field K] (σ : K →+* ℂ) {N n : ℕ} {g : Matrix (Fin N) (Fin n) K}
    {c : Matrix (Fin n) (Fin N) K} (h : g * c = 1) (A : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → ℂ) (a : Fin N) :
    ∑ k, (∑ m, σ (c k m) * A m a) * ∑ j, σ (g j k) * x j = ∑ m, A m a * x m := by sorry

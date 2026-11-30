-- Prove2me | Theorems.hex_35.hex_dc.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_analyticAt_of_immersion
-- name    : PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.analyticAt_of_immersion
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:31:08.629429+00:00
-- url     : https://prove2.me/theorems/35dc7401-e585-4de1-a41b-f3590d94b003
-- title:
--   Holomorphic Minor Charts: analytic At of immersion
-- statement:
--   The Holomorphic Minor Charts construction uses the analytic At of immersion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ContinuousAtOfClosedRel.lean#L62-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ContinuousAtOfClosedRel.lean#L62-L89

import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M Filter Topology Set

theorem PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.analyticAt_of_immersion {e e' : ℕ} {N : Type} [Fintype N] {f : (Fin e → ℂ) → N → ℂ}
    {h : (Fin e' → ℂ) → Fin e → ℂ} {g : (Fin e' → ℂ) → N → ℂ} {y : Fin e' → ℂ} (hf : AnalyticAt ℂ f (h y))
    (hker : (fderiv ℂ f (h y)).ker = ⊥) (hh : ContinuousAt h y) (hg : AnalyticAt ℂ g y)
    (hE : ∀ᶠ y' in 𝓝 y, f (h y') = g y') : AnalyticAt ℂ h y := by sorry

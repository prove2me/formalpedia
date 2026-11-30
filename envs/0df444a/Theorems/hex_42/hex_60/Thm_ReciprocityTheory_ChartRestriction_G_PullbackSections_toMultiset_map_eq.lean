-- Prove2me | Theorems.hex_42.hex_60.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_toMultiset_map_eq
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.toMultiset_map_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T10:33:05.891121+00:00
-- url     : https://prove2.me/theorems/4260bea5-5769-472b-8f8c-ded3294b47c0
-- title:
--   Pullback Sections: to Multiset map eq
-- statement:
--   The Pullback Sections construction uses the to Multiset map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/TaylorDiscriminants/Taylor.lean#L213-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/TaylorDiscriminants/Taylor.lean#L213-L227

import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open scoped ContDiff
variable {g : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.toMultiset_map_eq {ι : Type} [Fintype ι] (u : ι → Fin g → ℂ) (m : ι →₀ ℕ) :
    (Finsupp.toMultiset m).map u = ∑ l, Multiset.replicate (m l) (u l) := by sorry

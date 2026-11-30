-- Prove2me | Theorems.hex_44.hex_72.Thm_PositivityTheory_ThKCT_Unf_exists_cut
-- name    : PositivityTheory.ThKCT.Unf.exists_cut
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:37:56.775435+00:00
-- url     : https://prove2.me/theorems/4472e0d8-3035-5aa8-bc27-75dcbe7106fb
-- title:
--   Unf: exists cut
-- statement:
--   The Unf construction uses the exists cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/UnfAbs.lean#L92-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/UnfAbs.lean#L92-L98

import Definitions.hex_7d.hex_13.Def_Development_WeilBound_ThetaLifts_SmallCones_RightOfCompact
import Definitions.hex_6e.hex_76.Def_Development_WeilBound_CoreStatements_ThetaDilations_Nuabs
import Definitions.hex_62.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryRationalPointsCountableDiscreteFundDomain
import Definitions.hex_d3.hex_8d.Def_Development_WeilBound_ThetaLifts_SmallCones_UnfAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Set
open scoped ENNReal NNReal Pointwise
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Unf
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {N : Type} [TopologicalSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {T : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T]
  [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]
variable {μN : Measure N} [SigmaFinite μN] [IsFiniteMeasureOnCompacts μN] {nn : N → G} {ι : H →* G} {mm : T →* G} {χ : T →* ℝ≥0}
  (ν : Measure G) [ν.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure] (μT : Measure T) [μT.IsHaarMeasure]
omit [T2Space G] [LocallyCompactSpace G]

theorem PositivityTheory.ThKCT.Unf.exists_cut (Q : Subgroup G) [Countable Q] [DiscreteTopology Q] :
    ∃ 𝓖 : Set G, MeasurableSet 𝓖 ∧ (∀ x, ∑' q : Q, 𝓖.indicator (1 : G → ℝ≥0∞) (q.1 * x) = 1) ∧
      ∀ μ : Measure G, IsFundamentalDomain Q 𝓖 μ := by sorry

-- Prove2me | Theorems.hex_06.hex_ec.Thm_RootFieldNumerics_Ref_Comp_interior_preimage
-- name    : RootFieldNumerics.Ref.Comp.interior_preimage
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:08:48.845419+00:00
-- url     : https://prove2.me/theorems/06ec44b4-16ae-59fa-a06a-ac7365c5a338
-- title:
--   Comp: interior preimage
-- statement:
--   The Comp construction uses the interior preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/InteriorUnionEmpty.lean#L50-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/InteriorUnionEmpty.lean#L50-L81

import Mathlib
import Definitions.hex_29.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionCompatiblePullback
import Definitions.hex_8d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsMultiHomogIdealMap
import Definitions.hex_df.hex_79.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Degree
import Definitions.hex_56.hex_b7.Def_Development_WeilBound_CoreStatements_FlagImmersions_InteriorUnionEmpty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Ref RootFieldNumerics.Ref.Comp
open ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.PB Topology Filter

theorem RootFieldNumerics.Ref.Comp.interior_preimage {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Y] [CompactSpace Z]
    {h : Z → Y} (hh : Continuous h) {N T : Set Y} (hN : IsClosed N) (hNi : interior (h ⁻¹' N) = ∅)
    (hfib : ∀ x ∉ N, (h ⁻¹' {x}).ncard = 1) (hT : interior T = ∅) : interior (h ⁻¹' T) = ∅ := by sorry

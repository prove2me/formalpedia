-- Prove2me | Theorems.hex_15.hex_65.Thm_SheetDecomposition_hasSum_sheets
-- name    : SheetDecomposition.hasSum_sheets
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:12:59.588123+00:00
-- url     : https://prove2.me/theorems/156535b4-71c7-46a6-8807-83d3e230779d
-- title:
--   Sheet Decomposition: has Sum sheets
-- statement:
--   The Sheet Decomposition construction uses the has Sum sheets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/ContDiffAtBallPot.lean#L11-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/ContDiffAtBallPot.lean#L11-L64

import Mathlib
import Definitions.hex_73.hex_89.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsFundSet
import Definitions.hex_87.hex_dc.Def_Development_WeilBound_CoreStatements_VolumeEquality_ContDiffAtBallPot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open MeasureTheory Filter Topology Matrix GlobalTheory.CompanionTheory.Ar.Cusp
open scoped ENNReal ComplexOrder

theorem SheetDecomposition.hasSum_sheets {X M : Type*} [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M] {np : ℕ}
    (FF : Fin np → Set X) (pc : ℕ → Fin np) (B : ℕ → Set X) (d : Fin np → ℕ)
    (hB : ∀ m, B m ⊆ FF (pc m)) (g : Fin np → X → M) (t : X)
    (ht : ∀ k, t ∈ FF k → {m | pc m = k ∧ t ∈ B m}.encard = d k) :
    HasSum (fun m => (B m).indicator (g (pc m)) t) (∑ k, d k • (FF k).indicator (g k) t) := by sorry

-- Prove2me | Theorems.hex_1a.hex_ef.Thm_SheetDecomposition_short_finite
-- name    : SheetDecomposition.short_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:11:41.996984+00:00
-- url     : https://prove2.me/theorems/1aef08d8-0b7b-58f1-a26d-33e2fdf64060
-- title:
--   Sheet Decomposition: short finite
-- statement:
--   The Sheet Decomposition construction uses the short finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/LocInjA.lean#L110-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/LocInjA.lean#L110-L169

import Definitions.hex_73.hex_89.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsFundSet
import Definitions.hex_a3.hex_45.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContinuousHermitianMatrixFamily
import Definitions.hex_fa.hex_58.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsometryPreservesHermitianAndAction
import Definitions.hex_53.hex_50.Def_Development_WeilBound_CoreStatements_VolumeEquality_LocInjA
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
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]

theorem SheetDecomposition.short_finite {X : Type} [TopologicalSpace X] (R : X → RiemLat E g Λ) (hP : ∀ v, Continuous fun x => (R x).P v)
    (hH : Continuous fun x => (R x).Hm) (x₀ : X) (C : ℝ) :
    ∃ S : Set Λ, S.Finite ∧ ∀ᶠ x in 𝓝 x₀, ∀ v, reForm (R x) v v ≤ C → v ∈ S := by sorry

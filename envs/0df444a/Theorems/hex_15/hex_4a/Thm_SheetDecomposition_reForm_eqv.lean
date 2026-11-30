-- Prove2me | Theorems.hex_15.hex_4a.Thm_SheetDecomposition_reForm_eqv
-- name    : SheetDecomposition.reForm_eqv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:31:38.456561+00:00
-- url     : https://prove2.me/theorems/154ad1a8-954b-59da-8de6-19e036f8b125
-- title:
--   Sheet Decomposition: re Form eqv
-- statement:
--   The Sheet Decomposition construction uses the re Form eqv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/LocInjA.lean#L101-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/LocInjA.lean#L101-L104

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

theorem SheetDecomposition.reForm_eqv {R R' : RiemLat E g Λ} {γ : Λ ≃ₗ[𝓞 E] Λ} (hf : ∀ x y, R'.form (γ x) (γ y) = R.form x y)
    (h : R.EqvBy R' γ) (x y : Λ) : reForm R' (γ x) (γ y) = reForm R x y := by sorry

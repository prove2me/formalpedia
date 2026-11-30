-- Prove2me | Theorems.hex_03.hex_48.Thm_PositivityTheory_ThKG_Loc_Bump_semi_mul
-- name    : PositivityTheory.ThKG.Loc.Bump.semi_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:36:59.591958+00:00
-- url     : https://prove2.me/theorems/034870db-a2e6-5e26-ace8-aed1a9b523db
-- title:
--   Bump: semi mul
-- statement:
--   The Bump construction uses the semi mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/DictIrr.lean#L36-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/DictIrr.lean#L36-L54

import Definitions.hex_53.hex_79.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_ExistsDensity
import Definitions.hex_10.hex_db.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_DenseC
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_c4.hex_23.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_DictIrr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Bump
open MeasureTheory Filter Topology Set
open scoped SchwartzMap RealInnerProductSpace ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem PositivityTheory.ThKG.Loc.Bump.semi_mul (g : 𝓢(V, ℂ)) (k j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : V → ℂ) (B : ℝ), u.HasTemperateGrowth → 0 ≤ B →
    (∀ i ≤ j, ∀ x, ‖iteratedFDeriv ℝ i u x‖ ≤ B * (1 + ‖x‖)) →
    SchwartzMap.seminorm ℂ k j (SchwartzMap.smulLeftCLM ℂ u g) ≤ B * C := by sorry

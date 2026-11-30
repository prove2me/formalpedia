-- Prove2me | Theorems.hex_38.hex_1f.Thm_GroundTheory_Automorphic_ArchWhittaker_exists_Wt_bound
-- name    : GroundTheory.Automorphic.ArchWhittaker.exists_Wt_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:46:20.515687+00:00
-- url     : https://prove2.me/theorems/381f985e-098e-5a1a-99ef-e764a46a37ad
-- title:
--   Arch Whittaker: exists Wt bound
-- statement:
--   The Arch Whittaker construction uses the exists Wt bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L373-L390
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L373-L390

import Mathlib
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_3d.hex_68.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_WronskianEqZeroOfModerate
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H} {l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ}

theorem GroundTheory.Automorphic.ArchWhittaker.exists_Wt_bound (hl : hGL2.IsSmoothContinuous (πσ σ) l) {u : H} (hu : IsSm σ u) :
    ∃ (C : ℝ) (N : ℕ), ∀ t ≥ 0, ‖Wt σ l u t‖ ≤ C * Real.exp (2 * t) ^ N := by sorry

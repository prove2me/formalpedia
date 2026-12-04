-- Prove2me | Theorems.hex_31.hex_ee.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_exists_sq_bound_3bd7a8dae888
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_exists_sq_bound_3bd7a8dae888
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:05:51.856903+00:00
-- url     : https://prove2.me/theorems/31eef553-c36f-56d1-8d09-44754d148c01
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Nelson exists sq bound 3bd7a8dae888: P2 M Global Theory Companion Theory Hypotheses  HCA Nelson exists sq bound 3bd7a8dae888
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Nelson exists sq bound 3bd7a8dae888 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Nelson exists sq bound 3bd7a8dae888 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/NelsonExistsWordGrowthConstant.lean#L280-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/NelsonExistsWordGrowthConstant.lean#L280-L285

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_35.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_NelsonExistsWordGrowthConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Nelson
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {d : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_exists_sq_bound_3bd7a8dae888 (T : Module.End ℂ M) (V : Submodule ℂ M) [FiniteDimensional ℂ V] :
    ∃ s : ℝ, 0 ≤ s ∧ ∀ u ∈ V, ‖T u‖ ≤ s ^ 2 * ‖u‖ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Nelson».«exists_sq_bound» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_exists_sq_bound_3bd7a8dae888

-- Prove2me | Theorems.hex_11.hex_27.Thm_GlobalTheory_CompanionTheory_PushFam_decay_comp_of_norm_le
-- name    : GlobalTheory.CompanionTheory.PushFam.decay_comp_of_norm_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:08:38.955773+00:00
-- url     : https://prove2.me/theorems/11276085-9c63-52c8-a45f-ad0f3abb9300
-- title:
--   Push Fam: decay comp of norm le
-- statement:
--   The Push Fam construction uses the decay comp of norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanFamilyContinuity.lean#L12-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanFamilyContinuity.lean#L12-L32

import Mathlib
import Definitions.hex_fa.hex_2e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_UnramifiedSchwartzDensity_SchCut
import Definitions.hex_ec.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanFamilyContinuity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PushFam
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

theorem GlobalTheory.CompanionTheory.PushFam.decay_comp_of_norm_le (g : E → ℂ) (k : ℕ) (C : ℝ)
    (hC : ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖) ^ (-(k : ℝ))) (K : ℝ) :
    ∃ C' : ℝ, ∀ x y : E, ‖y‖ ≤ K * ‖x‖ → ‖g x‖ ≤ C' * (1 + ‖y‖) ^ (-(k : ℝ)) := by sorry

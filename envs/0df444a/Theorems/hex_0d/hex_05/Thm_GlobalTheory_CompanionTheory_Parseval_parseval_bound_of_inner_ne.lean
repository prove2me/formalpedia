-- Prove2me | Theorems.hex_0d.hex_05.Thm_GlobalTheory_CompanionTheory_Parseval_parseval_bound_of_inner_ne
-- name    : GlobalTheory.CompanionTheory.Parseval.parseval_bound_of_inner_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:41:41.065811+00:00
-- url     : https://prove2.me/theorems/0d059a48-9acc-532a-b87c-0eb53ab348e9
-- title:
--   Parseval: parseval bound of inner ne
-- statement:
--   The Parseval construction uses the parseval bound of inner ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParsevalBoundOfInnerNe.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParsevalBoundOfInnerNe.lean#L15-L18

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_71.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParsevalBoundMax
import Definitions.hex_a7.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParsevalBoundOfInnerNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Ad3 Ad3.LR Ad3.LR.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval

theorem GlobalTheory.CompanionTheory.Parseval.parseval_bound_of_inner_ne (Φ : Sw) (N : ℕ) : ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (h : M22) (v : ℝ),
    (Matrix.of h).det ≠ 0 → h 0 0 * h 0 1 + h 1 0 * h 1 1 ≠ 0 → ‖Ae Φ ε h v‖ ≤ C * Dk N h := by sorry

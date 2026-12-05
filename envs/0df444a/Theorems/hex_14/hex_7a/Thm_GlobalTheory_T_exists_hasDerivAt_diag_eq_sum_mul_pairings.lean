-- Prove2me | Theorems.hex_14.hex_7a.Thm_GlobalTheory_T_exists_hasDerivAt_diag_eq_sum_mul_pairings
-- name    : GlobalTheory.T.exists_hasDerivAt_diag_eq_sum_mul_pairings
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:30:22.569678+00:00
-- url     : https://prove2.me/theorems/147adb10-d665-5992-8b4a-31b9745f0848
-- title:
--   T: exists has Deriv At diag eq sum mul pairings
-- statement:
--   The T construction uses the exists has Deriv At diag eq sum mul pairings property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasDerivAtDiagSumProdPairingStatement.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasDerivAtDiagSumProdPairingStatement.lean#L8-L12

import Mathlib
import Definitions.hex_7d.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtDiagSumProdPairing
import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_a5.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockFormApply
import Definitions.hex_05.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtDiagSumProdPairingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_hasDerivAt_diag_eq_sum_mul_pairings : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ), (∀ q, (∀ x, β x q = 0) → q = 0) →
    ∀ M : ℝ → V →ₗ[ℝ] V →ₗ[ℝ] ℂ, (∀ x y, DifferentiableAt ℝ (fun t => M t x y) 0) →
    ∃ (n : ℕ) (qs qs' : Fin n → V) (cs : Fin n → ℂ), ∀ x,
      HasDerivAt (fun t => M t x x) (∑ i, cs i * (β x (qs i) : ℂ) * (β x (qs' i) : ℂ)) 0 := by sorry

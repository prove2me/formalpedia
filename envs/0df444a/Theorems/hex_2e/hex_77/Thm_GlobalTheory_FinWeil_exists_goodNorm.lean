-- Prove2me | Theorems.hex_2e.hex_77.Thm_GlobalTheory_FinWeil_exists_goodNorm
-- name    : GlobalTheory.FinWeil.exists_goodNorm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:00:14.839207+00:00
-- url     : https://prove2.me/theorems/2e77601d-d29e-5e84-bf8b-e4637d501dd2
-- title:
--   Fin Weil: exists good Norm
-- statement:
--   The Fin Weil construction uses the exists good Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsGoodIndexNormalizationNegativeInert.lean#L92-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsGoodIndexNormalizationNegativeInert.lean#L92-L125

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_78.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActAApply
import Definitions.hex_8c.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCmIdempotentsSelectConjugatePrimes
import Definitions.hex_fa.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGoodIndexNormalizationNegativeInert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.FinWeil
open scoped BigOperators Pointwise
open GlobalTheory GlobalTheory.FinWeil

theorem GlobalTheory.FinWeil.exists_goodNorm : ∀ D : D7, ∃ lam : ℕ →* ℂ, GoodNorm (sgO D) lam ∧ ∀ n : ℕ, n ≠ 0 → (∀ q : ℕ, q.Prime → InertQ D q → ¬ q ∣ n) → lam n = (Real.sqrt n : ℂ) := by sorry

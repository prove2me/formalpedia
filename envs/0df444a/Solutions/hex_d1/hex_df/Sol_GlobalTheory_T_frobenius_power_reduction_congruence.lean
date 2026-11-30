-- Prove2me | solution 1 for GlobalTheory.T.frobenius_power_reduction_congruence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:35:41.926789+00:00
-- url     : https://prove2.me/submissions/d0e06c93-a1c2-4f2d-bf12-d6a97a17eeed

import Mathlib
import Definitions.hex_5a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrobeniusPowerReductionCongruence
import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_32.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrobeniusPowerReductionCongruenceStatement
import Theorems.hex_dc.hex_0f.Thm_GlobalTheory_aeval_qq_pow_sub_lt_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 Polynomial
open scoped NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Ωl : Type) [Field Ωl] [Algebra (O0 p) Ωl], IsClo p Ωl → ∀ (v : Valuation Ωl ℝ≥0), (∀ x : Ωl, v x ≤ 1 ↔ IsInt p x) → v (p : Ωl) < 1 → ∀ (T : Tower p Ωl) (n : ℕ) (f : (O0 p)[X]), f.natDegree < p ^ n → v (aeval (T.qq n) f ^ (p ^ n) - algebraMap (O0 p) Ωl (∑ i ∈ Finset.range (p ^ n), f.coeff i ^ (p ^ n) * qO p ^ i)) < 1 := by
  first | exact @GlobalTheory.aeval_qq_pow_sub_lt_one | exact GlobalTheory.aeval_qq_pow_sub_lt_one | (intros; apply GlobalTheory.aeval_qq_pow_sub_lt_one <;> assumption)
end _root_.GlobalTheory.T

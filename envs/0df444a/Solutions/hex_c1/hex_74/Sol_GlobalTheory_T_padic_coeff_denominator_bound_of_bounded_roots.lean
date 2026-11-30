-- Prove2me | solution 1 for GlobalTheory.T.padic_coeff_denominator_bound_of_bounded_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:19:35.467509+00:00
-- url     : https://prove2.me/submissions/d80245da-2868-43b6-9de5-73d7fca997b9

import Mathlib
import Definitions.hex_2c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicCoeffDenominatorBoundOfBoundedRoots
import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_b7.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicCoeffDenominatorBoundOfBoundedRootsStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_00.hex_8c.Thm_GlobalTheory_padic_denom_coeff_of_roots_bounded


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (q : Polynomial ℚ), q.Monic → ∀ k : ℕ, (∀ μ : PadicAlgCl p, (q.map (algebraMap ℚ (PadicAlgCl p))).IsRoot μ → ‖μ‖ ≤ (p : ℝ) ^ k) → ∀ i, ∃ m : ℕ, m.Coprime p ∧ ∃ a : ℤ, ((p ^ (k * q.natDegree) * m : ℕ) : ℚ) * q.coeff i = a := by
  first | (exact @GlobalTheory.padic_denom_coeff_of_roots_bounded) | (exact GlobalTheory.padic_denom_coeff_of_roots_bounded) | (intros; apply GlobalTheory.padic_denom_coeff_of_roots_bounded  <;> assumption)
end _root_.GlobalTheory.T

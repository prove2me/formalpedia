-- Prove2me | solution 1 for GlobalTheory.T.regular_elements_bounded_padic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:42:32.865869+00:00
-- url     : https://prove2.me/submissions/80f8531c-9d1e-4ce9-a38a-b69cebf64d00

import Mathlib
import Definitions.hex_9e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatProductFormula
import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_3a.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularElementsBoundedPadic
import Theorems.hex_24.hex_83.Thm_GlobalTheory_FixBound_bounded_of_support


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (K' : Subgroup (Gr G 1)) (f' : Gr G 1 → ℂ), IsTest (sigG G 1) (KHT p G.m G.n 1 G.Fw) K' f' → ∀ (β : G.Cˣ) (h₂ : Gr G 1), ∃ (B : ℝ) (e : ℕ), ∀ y : grp G β, f' (h₂⁻¹ * toP1 G β y * h₂) ≠ 0 → (∀ (w : Fin G.m) (a b : Fin G.n), ‖((G.rho w (((y : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C) a b : G.Fw w) : PadicAlgCl p)‖ ≤ B ∧ ‖((G.rho w (sh G (((y : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C)) a b : G.Fw w) : PadicAlgCl p)‖ ≤ B) ∧ ∃ (k : ℤ) (m : ℕ), ¬ p ∣ m ∧ (((y : G.Cˣ × ℚˣ).2 : ℚˣ) : ℚ)⁻¹ * (p : ℚ) ^ e = k / m := by
  first | (exact @GlobalTheory.FixBound.bounded_of_support) | (exact GlobalTheory.FixBound.bounded_of_support) | (intros; apply GlobalTheory.FixBound.bounded_of_support <;> assumption)
end _root_.GlobalTheory.T

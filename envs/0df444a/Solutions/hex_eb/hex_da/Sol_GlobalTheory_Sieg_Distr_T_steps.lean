-- Prove2me | solution 1 for GlobalTheory.Sieg.Distr.T_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:22:01.870275+00:00
-- url     : https://prove2.me/submissions/b8aa09d7-bd1a-4d17-b500-0728eb7e1804

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProdSmoothedThetaQProductDistribution
import Theorems.hex_8f.hex_cf.Thm_GlobalTheory_Sieg_Distr_T_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam
noncomputable section
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.Distr
open Filter Topology Finset
namespace GlobalTheory.Sieg.Distr
theorem _root_.solution {q : ℂ} (hq : ‖q‖ < 1) (h0 : q ≠ 0) {u : ℂ} (hu : u ≠ 0) (k : ℕ) :
    T q u = (-u) ^ k * q ^ (k.choose 2) * T q (q ^ k * u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, T_step hq h0 (mul_ne_zero (pow_ne_zero k h0) hu), Nat.choose_succ_succ' k 1, Nat.choose_one_right]
    rw [← mul_assoc q, ← pow_succ']
    ring
end GlobalTheory.Sieg.Distr

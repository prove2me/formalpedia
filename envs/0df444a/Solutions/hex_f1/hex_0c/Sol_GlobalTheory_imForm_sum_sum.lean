-- Prove2me | solution 1 for GlobalTheory.imForm_sum_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:13:10.428592+00:00
-- url     : https://prove2.me/submissions/c47e559d-33f8-4be4-b9e1-6df141006de1

import Mathlib
import Definitions.hex_72.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeTwoMulOfForallScale
import Definitions.hex_92.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtGramOfImFormConst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open scoped ContDiff
noncomputable section
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {g : ℕ} {ι : Type*} [Fintype ι] (H : Matrix (Fin g) (Fin g) ℂ)
    (c d : ι → ℝ) (x : ι → Fin g → ℂ) :
    imForm H (∑ s, c s • x s) (∑ s, d s • x s) =
      ∑ s, ∑ s', c s * d s' * imForm H (x s) (x s') := by
  rw [map_sum (imForm H), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul (imForm H), LinearMap.smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [map_smul, smul_eq_mul]
  ring
end GlobalTheory

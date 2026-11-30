-- Prove2me | solution 1 for GlobalTheory.UnipotentFibration.flipMap_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:29:38.635173+00:00
-- url     : https://prove2.me/submissions/9ffadf03-c0d9-4df9-8419-582d3602d3dc

import Mathlib
import Definitions.hex_98.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfFibre
import Theorems.hex_a5.hex_c9.Thm_GlobalTheory_UnipotentFibration_pair_smul_fst
import Theorems.hex_27.hex_8f.Thm_GlobalTheory_UnipotentFibration_pair_smul_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.UnipotentFibration
variable {G : Type} [Group G]
variable {P N : Subgroup G} {hnorm : ∀ p ∈ P, ∀ n ∈ N, p * n * p⁻¹ ∈ N}
namespace GlobalTheory.UnipotentFibration
theorem _root_.solution (g : pairGroup P N hnorm) (z : N × G) :
    flipMap N (g • z) = pairSwap g • flipMap N z := by
  ext
  · simp [flipMap, pair_smul_fst, pairSwap, mul_assoc]
  · simp [flipMap, pair_smul_fst, pair_smul_snd, pairSwap, mul_assoc]
end GlobalTheory.UnipotentFibration

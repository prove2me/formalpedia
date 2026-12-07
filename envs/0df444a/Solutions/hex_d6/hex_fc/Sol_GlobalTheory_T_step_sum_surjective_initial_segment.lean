-- Prove2me | solution 1 for GlobalTheory.T.step_sum_surjective_initial_segment
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:51:49.733477+00:00
-- url     : https://prove2.me/submissions/af16883f-7664-4728-905d-a0f938fb568f

import Mathlib
import Definitions.hex_37.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepSumSurjectiveInitialSegment
import Mathlib
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_61.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepSumSurjectiveInitialSegmentStatement
import Theorems.hex_e1.hex_a1.Thm_GlobalTheory_stepSum_surj_of_initial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar GlobalTheory.IdTorus
open GlobalTheory.Doubling (absE conjUnit)
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {r : ℕ} {S : Finset (Fin r)}, (∀ k ∈ S, ∀ i, i ≤ k → i ∈ S) → ∀ (v : Fin r → ℝ), (∀ i ∉ S, v i = 0) → ∃ u, stepSum S u = v := by
  first | exact @GlobalTheory.stepSum_surj_of_initial | exact GlobalTheory.stepSum_surj_of_initial | (intros; apply GlobalTheory.stepSum_surj_of_initial <;> assumption)
end _root_.GlobalTheory.T

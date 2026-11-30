-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_proof_744128eae403
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:45:27.699787+00:00
-- url     : https://prove2.me/submissions/3b89e0d6-5a9b-4b3b-b41c-2fe8f4459355

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_ed.hex_45.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PPullbackMulMem
import Theorems.hex_7f.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_intVec_mul_4519611864cd
import Theorems.hex_07.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_perFactor_mul_54376e611249
import Theorems.hex_3b.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_autFactor_mul_f672f4d0f67d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.KeyFormula
open Complex Matrix Real
noncomputable section
open RigSymForm
namespace GroundTheory.Heights₂.Heights.KeyFormula
namespace PullbackMulMem
theorem _root_.solution : PullbackMulMem.Statement := by
  intro P m N f hf
  have hS : ∀ n, P.S n = thetaSec P.pt P.ch n := fun n => by
    rw [← P.span_eq n, Submodule.span_eq]
  rw [hS] at hf ⊢
  obtain ⟨hd, h1, h2⟩ := hf
  refine ⟨hd.comp (differentiable_id.const_smul (m : ℂ)), fun v z => ?_, fun u z => ?_⟩
  · show f ((m : ℂ) • (z + intVec v)) = perFactor P.ch (N * m ^ 2) v * f ((m : ℂ) • z)
    rw [smul_add, ← PullbackMulMem.intVec_mul, h1, PullbackMulMem.perFactor_mul]
  · show f ((m : ℂ) • (z + P.pt.τ *ᵥ intVec u)) =
      autFactor P.pt P.ch (N * m ^ 2) u z * f ((m : ℂ) • z)
    rw [smul_add, ← Matrix.mulVec_smul, ← PullbackMulMem.intVec_mul, h2, PullbackMulMem.autFactor_mul]
end PullbackMulMem
end GroundTheory.Heights₂.Heights.KeyFormula

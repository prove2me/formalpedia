-- Prove2me | solution 1 for GlobalTheory.T.minNormTensor_stabilizer_conjTranspose_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:25:41.441695+00:00
-- url     : https://prove2.me/submissions/443256b7-ee2e-4442-95e4-958cc9afaf2b

import Mathlib
import Definitions.hex_72.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MinNormTensorStabilizerConjTransposeInvariant
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_41.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MinNormTensorStabilizerConjTransposeInvariantStatement
import Theorems.hex_61.hex_d2.Thm_GlobalTheory_ClassFin_act_conjTranspose_of_isMinVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) (d : Fin m → ℕ) (v : TIdx ι d → ℂ), IsMinVec d v → ∀ g : Matrix ι ι ℂ, g.det = 1 → act d v g = v → act d v gᴴ = v := by
  first | exact @GlobalTheory.ClassFin.act_conjTranspose_of_isMinVec | exact GlobalTheory.ClassFin.act_conjTranspose_of_isMinVec | (intros; apply GlobalTheory.ClassFin.act_conjTranspose_of_isMinVec <;> assumption)
end _root_.GlobalTheory.T

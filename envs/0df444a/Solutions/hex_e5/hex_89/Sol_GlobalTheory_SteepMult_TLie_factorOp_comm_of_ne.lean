-- Prove2me | solution 1 for GlobalTheory.SteepMult.TLie.factorOp_comm_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:19:38.738228+00:00
-- url     : https://prove2.me/submissions/cdc202a7-d111-46e1-bed6-0d973020af53

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_6c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorActionIsLieAction
import Theorems.hex_b9.hex_0c.Thm_GlobalTheory_SteepMult_TLie_factorOp_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.TLie
variable {R S : ℕ}
variable {W : Type} [AddCommGroup W] [Module ℂ W]
theorem solution (k : ℕ) {i j : Fin k} (hij : i ≠ j) (Y Z : Mat R S) :
    (factorOp k i Y * factorOp k j Z : Module.End ℂ ((Fin k → NC R S) → W)) =
      factorOp k j Z * factorOp k i Y := by
  refine LinearMap.ext fun Ψ => funext fun g => ?_
  simp only [Module.End.mul_apply, factorOp_apply, Function.update_of_ne hij,
    Function.update_of_ne hij.symm, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [smul_comm, Function.update_comm hij]

-- Prove2me | solution 1 for GlobalTheory.SteepMult.tAct_Eab_self_apply
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:20:47.309918+00:00
-- url     : https://prove2.me/submissions/fc32823e-9f9a-4e9e-8f59-a74ea6c4f7dc

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_fe.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorActionWeightDecomposition
import Theorems.hex_eb.hex_d9.Thm_GlobalTheory_SteepMult_adP_Eab_self
import Theorems.hex_8f.hex_32.Thm_GlobalTheory_SteepMult_tAct_apply
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult
theorem solution {R S k : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W] (actW : Mat R S →ₗ[ℂ] Module.End ℂ W)
    (c : Ix R S) (Ψ : (Fin k → NC R S) → W) (g : Fin k → NC R S) :
    tAct k actW (Eab c c) Ψ g = actW (Eab c c) (Ψ g) +
      (∑ i, ((if (g i).1.1 = c then 1 else 0) - (if (g i).1.2 = c then 1 else 0) : ℂ)) • Ψ g := by
  rw [tAct_apply, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (g i)]
  · simp [adP_Eab_self]
  · intro x _ hx
    simp [adP_Eab_self, hx]
  · simp

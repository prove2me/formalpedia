-- Prove2me | solution 1 for GlobalTheory.UnitaryTrick.hasModel_nat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:54:06.186024+00:00
-- url     : https://prove2.me/submissions/5c2eebcc-6bdb-41a2-b5a1-a98f628b04c7

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightModuleUnitaryForm
import Theorems.hex_4e.hex_d5.Thm_GlobalTheory_UnitaryTrick_HasModel_add
import Theorems.hex_9a.hex_fd.Thm_GlobalTheory_UnitaryTrick_hasModel_char
import Theorems.hex_f1.hex_4a.Thm_GlobalTheory_UnitaryTrick_hasModel_initial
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
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult GlobalTheory.TensorHW GlobalTheory.BlockReps
open Matrix
open scoped Kronecker
open GlobalTheory GlobalTheory.UnitaryTrick
variable {R S : ℕ}
theorem solution (N : ℕ) : ∀ n : Ix R S → ℕ, (∀ x, n x ≤ N) → (∀ a b, posC a b → n b ≤ n a) →
    HasModel fun x => (n x : ℚ) := by
  induction N with
  | zero =>
    intro n hn _
    exact hasModel_char _ fun a b _ => by rw [Nat.le_zero.1 (hn a), Nat.le_zero.1 (hn b)]
  | succ N ih =>
    intro n hn hd
    have := (hasModel_initial (fun x => 0 < n x) fun a b hab hb => hb.trans_le (hd a b hab)).add
      (ih (fun x => n x - 1) (fun x => by have := hn x; omega) fun a b hab => by have := hd a b hab; omega)
    convert this using 1
    ext x
    rcases h : n x with _ | m <;> simp [h, add_comm]

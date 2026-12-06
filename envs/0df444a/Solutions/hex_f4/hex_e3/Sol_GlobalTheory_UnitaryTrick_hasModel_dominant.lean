-- Prove2me | solution 1 for GlobalTheory.UnitaryTrick.hasModel_dominant
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:54:06.134152+00:00
-- url     : https://prove2.me/submissions/dd155700-df82-4d2a-8de8-661265fe3ed5

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightModuleUnitaryForm
import Theorems.hex_71.hex_9d.Thm_GlobalTheory_TensorHW_same_of_pos
import Theorems.hex_4e.hex_d5.Thm_GlobalTheory_UnitaryTrick_HasModel_add
import Theorems.hex_9a.hex_fd.Thm_GlobalTheory_UnitaryTrick_hasModel_char
import Theorems.hex_f1.hex_4a.Thm_GlobalTheory_UnitaryTrick_hasModel_initial
import Theorems.hex_1d.hex_e3.Thm_GlobalTheory_UnitaryTrick_lastIx_eq
import Theorems.hex_0b.hex_00.Thm_GlobalTheory_UnitaryTrick_lastIx_pos
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult GlobalTheory.TensorHW GlobalTheory.BlockReps
open Matrix
open scoped Kronecker
namespace GlobalTheory.UnitaryTrick
variable {R S : ℕ}
lemma hasModel_nat (N : ℕ) : ∀ n : Ix R S → ℕ, (∀ x, n x ≤ N) → (∀ a b, posC a b → n b ≤ n a) →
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
end GlobalTheory.UnitaryTrick
end
end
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
theorem solution (Λ : Ix R S → ℚ) (h : ∀ a b, posC a b → ∃ k : ℕ, Λ a - Λ b = k) : HasModel Λ := by
  have : ∀ a, ∃ k : ℕ, Λ a - Λ (lastIx a) = k := fun a => by
    rcases lastIx_pos a with e | e
    · exact ⟨0, by rw [← e]; simp⟩
    · exact h _ _ e
  choose n hn using this
  have := (hasModel_char (fun a => Λ (lastIx a)) fun a b hab => by rw [lastIx_eq hab]).add
    (hasModel_nat (Finset.univ.sup n) n (fun x => Finset.le_sup (Finset.mem_univ x)) fun a b hab => by
      obtain ⟨k, hk⟩ := h a b hab
      have h1 := hn a
      have h2 := hn b
      rw [lastIx_eq (same_of_pos hab)] at h1
      have : (n a : ℚ) = n b + k := by linarith
      have : n a = n b + k := by exact_mod_cast this
      omega)
  convert this using 1
  ext x
  simp [← hn x]

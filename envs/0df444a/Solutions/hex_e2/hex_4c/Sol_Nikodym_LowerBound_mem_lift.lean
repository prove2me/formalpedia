-- Prove2me | solution 1 for Nikodym.LowerBound.mem_lift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-28T20:59:29.753134+00:00
-- url     : https://prove2.me/submissions/58a4d568-7ce3-450b-a977-6b40a6d34de3

import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}

set_option maxHeartbeats 400000 in
theorem solution {S : Set (Fin d → ℕ)} {β : Fin (d + 1) → ℕ} : β ∈ lift S ↔ Fin.init β ∈ S := by
  first
  | rfl
  | (simp; done)
  | (simp_all; done)
  | decide
  | (ext <;> simp)
  | (norm_num; done)
  | omega
  | (aesop)
  | (simp [Fin.init, lift]; done)
  | (simp [Fin.init, lift] <;> ring)
  | (unfold Fin.init lift <;> simp)
  | (simp only [Fin.init, lift] <;> rfl)

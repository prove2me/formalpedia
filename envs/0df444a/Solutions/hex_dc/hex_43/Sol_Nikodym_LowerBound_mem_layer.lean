-- Prove2me | solution 1 for Nikodym.LowerBound.mem_layer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:44:24.451249+00:00
-- url     : https://prove2.me/submissions/08c82a1a-953b-471d-9461-263401afda8f

import Mathlib
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Function
variable {N : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {S : Set (Fin N → ℕ)} {t : ℕ} {α : Fin N → ℕ} :
    α ∈ layer S t ↔ ∑ i, α i = t ∧ α ∈ S := by
  classical
  simp [layer, Nat.mem_antidiagonalTuple]
end Nikodym.LowerBound

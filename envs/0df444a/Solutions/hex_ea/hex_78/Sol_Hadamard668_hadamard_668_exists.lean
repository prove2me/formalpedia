-- Prove2me | solution 1 for Hadamard668.hadamard_668_exists
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:56:37.647152+00:00
-- url     : https://prove2.me/submissions/362d0a24-53a0-49b1-a9a6-5802719b6c97

import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
import Definitions.hex_e5.hex_a3.Def_Hadamard668_Solution
import Theorems.hex_0e.hex_e7.Thm_Hadamard668_matrix668_entry_sign
import Theorems.hex_f0.hex_43.Thm_Hadamard668_matrix668_row_norm
import Theorems.hex_c8.hex_e4.Thm_Hadamard668_matrix668_row_orthogonal


set_option autoImplicit true
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution :
    ∃ H : Matrix (Fin 668) (Fin 668) ℤ, IsHadamard H := by
  refine ⟨matrix668, ?_⟩
  unfold IsHadamard
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    exact matrix668_entry_sign i j
  · intro i
    exact matrix668_row_norm i
  · intro i k hne
    exact matrix668_row_orthogonal hne
end Hadamard668

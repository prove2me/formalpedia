-- Prove2me | solution 1 for Hadamard668.signs_of_all
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:22:30.516904+00:00
-- url     : https://prove2.me/submissions/06979485-f8f6-4cc4-9401-16a5cf9a2f68

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {xs : List ℤ}
    (h : xs.all signOK = true) : ∀ x ∈ xs, x = -1 ∨ x = 1 := by
  intro x hx
  have h' := (List.all_eq_true.mp h) x hx
  simpa [signOK] using h'
end Hadamard668

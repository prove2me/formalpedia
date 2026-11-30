-- Prove2me | solution 1 for Hadamard668.div_mod_lex_order
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:23:39.502062+00:00
-- url     : https://prove2.me/submissions/90aaeb0a-f85d-4664-abb6-19c2ebd088de

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {x y : Nat} (hxy : x < y) :
    x / 166 < y / 166 ∨
      (x / 166 = y / 166 ∧ x % 166 < y % 166) := by
  have hx := Nat.div_add_mod x 166
  have hy := Nat.div_add_mod y 166
  have hxm := Nat.mod_lt x (by omega : 0 < 166)
  have hym := Nat.mod_lt y (by omega : 0 < 166)
  by_cases hq : x / 166 < y / 166
  · exact Or.inl hq
  · right
    have hqle : y / 166 ≤ x / 166 := by omega
    have heq : x / 166 = y / 166 := by omega
    have hrem : x % 166 < y % 166 := by omega
    exact ⟨heq, hrem⟩
end Hadamard668

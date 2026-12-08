-- Prove2me | solution 2 for Hadamard668.div_mod_lex_order
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:20:15.074046+00:00
-- url     : https://prove2.me/submissions/eeb42f43-2659-4284-8740-cfd62ea303f3

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
theorem solution {x y : Nat} (hxy : x < y) :
    x / 166 < y / 166 ∨
      (x / 166 = y / 166 ∧ x % 166 < y % 166) := by
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop

-- Prove2me | solution 3 for Nikodym.LowerBound.cum_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:39:53.003877+00:00
-- url     : https://prove2.me/submissions/d08b1b97-ed35-4c58-9fe6-52620ea26e9e

import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
theorem solution (S : Set (Fin d → ℕ)) : cum S 0 = layerCard S 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold cum; try unfold layerCard; first | rfl | simp_all | ring | omega | grind | aesop)

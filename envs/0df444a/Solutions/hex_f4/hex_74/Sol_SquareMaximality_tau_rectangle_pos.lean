-- Prove2me | solution 1 for SquareMaximality.tau_rectangle_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:03:15.691409+00:00
-- url     : https://prove2.me/submissions/07aaaf78-b059-43fe-a018-6b4fb4db6c5a

import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph
import Definitions.hex_ae.hex_d8.Def_SquareMaximality_Infrastructure
import Theorems.hex_2c.hex_0b.Thm_SquareMaximality_rectangle_connected
import Theorems.hex_43.hex_ea.Thm_SquareMaximality_tau_pos_iff_connected


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SimpleGraph
namespace SquareMaximality
theorem _root_.solution (a b : ℤ) {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    0 < tau (rectangle a b r s) :=
  (tau_pos_iff_connected _).mpr (rectangle_connected a b hr hs)
end SquareMaximality

-- Prove2me | solution 3 for H65K.Edge.restBox0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:19:50.135768+00:00
-- url     : https://prove2.me/submissions/945bd236-9ba9-4e06-bed3-502123821a86

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
theorem solution :
    boxOK E.tn E.tq E.N (E.pc 0) E.D0 E.reLo0 E.reHi0 E.imLo0 E.imHi0 E.Qp0 E.Rn0 E.Rd0 E.qlo0 E.qhi0 = true := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold boxOK; try unfold E.tn; try unfold E.tq; first | rfl | ring | abel | norm_num | simp_all | grind)

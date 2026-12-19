-- Prove2me | solution 1 for JwsCrit.accept_without_crit
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T23:35:30.098074+00:00
-- url     : https://prove2.me/submissions/ea68cfbd-c4bc-4bee-bd56-475a01a823c1

import Mathlib
import Definitions.hex_a8.hex_ec.Def_JwsCrit

namespace JwsCrit

theorem aux_main_accept_without_crit (sup : List String) (h : Header) (hc : "crit" ∉ h.names) :
    processable sup h := by
  intro hc'
  exact absurd hc' hc

end JwsCrit

open JwsCrit

theorem solution (sup : List String) (h : Header) (hc : "crit" ∉ h.names) :
    processable sup h :=
  JwsCrit.aux_main_accept_without_crit sup h hc

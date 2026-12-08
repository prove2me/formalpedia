-- Prove2me | solution 1 for F129LineJoinMultipartiteCore.cone_L_border_eval
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T20:29:21.609484+00:00
-- url     : https://prove2.me/submissions/d0a525ba-cae4-4a93-9b78-daee32e7f3a4

import Mathlib.Tactic.Ring

theorem solution (n r : Int) :
    (n + r - 1) * r - (r - 1) * (n + r) = n := by
  ring

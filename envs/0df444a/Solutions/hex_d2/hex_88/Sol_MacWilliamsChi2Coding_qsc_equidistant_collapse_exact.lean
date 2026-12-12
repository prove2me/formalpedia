-- Prove2me | solution 1 for MacWilliamsChi2Coding.qsc_equidistant_collapse_exact
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:36:26.235197+00:00
-- url     : https://prove2.me/submissions/9ae71bd8-786e-44db-9bc7-e9576c274771

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution (Ad d : Nat) (x : Q) :
    qPowerSum x [(d, Ad)] = Q.add (Q.mul (Q.ofNat Ad) (Q.pow x d)) (Q.ofNat 0) := by
  rfl

-- Prove2me | solution 2 for MacWilliamsChi2Coding.qsc_equidistant_collapse_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:41:27.287229+00:00
-- url     : https://prove2.me/submissions/362e753f-eaf5-4d3a-9e9b-848cd10db314

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution (Ad d : Nat) (x : Q) :
    qPowerSum x [(d, Ad)] = Q.add (Q.mul (Q.ofNat Ad) (Q.pow x d)) (Q.ofNat 0) := rfl

-- Prove2me | solution 1 for MacWilliamsChi2Coding.qsc_primal_lower_strictly_pos
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:40:42.144051+00:00
-- url     : https://prove2.me/submissions/c1db8f42-c02f-4970-a542-51342c127863

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution (Ad d : Nat) (x : Q)
    (hAd : 0 < Ad) (hx : Q.lt (Q.ofNat 0) x) :
    Q.lt (Q.ofNat 0) (Q.mul (Q.ofNat Ad) (Q.pow x d)) := by
  have hx' : 0 < x.num := by simpa [Q.lt, Q.ofNat] using hx
  have hp (n : Nat) : 0 < (Q.pow x n).num := by
    induction n with
    | zero => exact (by decide : (0 : Int) < 1)
    | succ n ih => exact Int.mul_pos hx' ih
  have hA : (0 : Int) < Ad := by omega
  simpa [Q.lt, Q.ofNat, Q.mul] using Int.mul_pos hA (hp d)

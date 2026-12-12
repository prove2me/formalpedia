-- Prove2me | solution 2 for MacWilliamsChi2Coding.qsc_primal_lower_strictly_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:41:10.712096+00:00
-- url     : https://prove2.me/submissions/4f4e20fd-2753-46fc-b4b4-fa8e179e778b

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W
import Theorems.hex_7a.hex_f3.Thm_MacWilliamsChi2Coding_Q_pow_pos

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution (Ad d : Nat) (x : Q)
    (hAd : 0 < Ad) (hx : Q.lt (Q.ofNat 0) x) :
    Q.lt (Q.ofNat 0) (Q.mul (Q.ofNat Ad) (Q.pow x d)) := by
  have hp := Q.pow_pos hx d
  simp only [Q.lt, Q.mul, Q.ofNat] at hp ⊢
  have h1 : (0 : Int) < (Ad : Int) := by omega
  have h2 : (0 : Int) < (Q.pow x d).num := by omega
  have h3 : 0 < (Ad : Int) * (Q.pow x d).num := Int.mul_pos h1 h2
  omega

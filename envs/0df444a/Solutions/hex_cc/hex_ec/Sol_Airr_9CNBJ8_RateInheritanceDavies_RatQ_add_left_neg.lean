-- Prove2me | solution 1 for Airr_9CNBJ8.RateInheritanceDavies.RatQ.add_left_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:33:14.884378+00:00
-- url     : https://prove2.me/submissions/e2ba8085-8c72-4c76-a125-f695a086ef64

import Definitions.hex_17.hex_12.Def_RateInheritanceDavies_9CNBJ8

open Airr_9CNBJ8.RateInheritanceDavies Airr_9CNBJ8.RateInheritanceDavies.RatQ Airr_9CNBJ8 RateInheritanceDavies RatQ

theorem solution (x : RatQ) : -x + x = 0 :=
  Quotient.inductionOn x fun a => Quotient.sound (by
    show (-a.num * a.den + a.num * a.den) * 1 = 0 * (a.den * a.den)
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul])

-- Prove2me | solution 2 for Airr_9CNBJ8.RateInheritanceDavies.RatQ.mul_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:35:06.055845+00:00
-- url     : https://prove2.me/submissions/678d7607-f609-41fb-a1c8-21e6ce1c0851

import Definitions.hex_17.hex_12.Def_RateInheritanceDavies_9CNBJ8

open Airr_9CNBJ8.RateInheritanceDavies Airr_9CNBJ8.RateInheritanceDavies.RatQ Airr_9CNBJ8 RateInheritanceDavies RatQ

theorem solution (x : RatQ) : x * 0 = 0 := by
  induction x using Quotient.inductionOn with | h a =>
  apply Quotient.sound
  show rawEquiv _ _
  simp [rawEquiv, rawMul, ofInt, mk]

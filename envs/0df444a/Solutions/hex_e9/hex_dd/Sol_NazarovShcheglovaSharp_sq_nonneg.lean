-- Prove2me | solution 1 for NazarovShcheglovaSharp.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:23:19.569309+00:00
-- url     : https://prove2.me/submissions/57bf60a8-f57c-47e8-90a4-f1632c319a5b

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B

open NazarovShcheglovaSharp

theorem solution (a : Int) : 0 ≤ a * a := by
  if h : 0 ≤ a then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hn hn
    have heq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    omega

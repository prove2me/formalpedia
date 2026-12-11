-- Prove2me | solution 1 for NazarovShcheglovaSharp.T53_bspline_rolle_unimodality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:31:12.976586+00:00
-- url     : https://prove2.me/submissions/d5143a0e-324c-4448-8fda-4c706dbad425

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B

open NazarovShcheglovaSharp

theorem solution (n Z : Nat) (hn : 2 ≤ n) (h : Z + (n - 2) ≤ n - 1) :
    Z ≤ 1 := by omega

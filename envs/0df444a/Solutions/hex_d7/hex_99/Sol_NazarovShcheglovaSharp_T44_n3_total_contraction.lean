-- Prove2me | solution 1 for NazarovShcheglovaSharp.T44_n3_total_contraction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:28:51.195275+00:00
-- url     : https://prove2.me/submissions/ad73dab3-b5b9-45f6-acc4-a2f2094e2fc8

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B

open NazarovShcheglovaSharp

theorem solution : 2 + 1 = 3 ∧ (3 : Nat) < 4 := ⟨rfl, by omega⟩

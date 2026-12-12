-- Prove2me | solution 1 for PermutohedronHallSharp.six_nonneg_weighted_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:31:02.107408+00:00
-- url     : https://prove2.me/submissions/6c70ba54-d903-4236-b05f-8dc1d4884b44

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp

theorem solution (a b c d e f : Int)
    (ha : a ≥ 0) (hb : b ≥ 0) (hc : c ≥ 0) (hd : d ≥ 0) (he : e ≥ 0) (hf : f ≥ 0)
    (hsum : 36 * a + 24 * b + 8 * c + 6 * d + e + 2 * f = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 :=
  ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

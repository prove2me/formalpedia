-- Prove2me | solution 1 for CommutatorMagic.dyson_denominator_strict_ordering
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:35:29.887592+00:00
-- url     : https://prove2.me/submissions/4704173d-9bbc-4f88-bd74-9efe45bd6e02

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution (m k : Nat) :
    2 * (m - k) < 2 * (m - k) + 1 ∧
    2 * (m - k) + 1 < 2 * (m - k) + 2 ∧
    2 * (m - k) + 2 < 2 * (m - k) + 4 :=
  ⟨by omega, by omega, by omega⟩

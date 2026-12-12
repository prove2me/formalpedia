-- Prove2me | solution 1 for CovariantQECGeometry.lncy_decoder_fin16_partition_and_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:53:28.073788+00:00
-- url     : https://prove2.me/submissions/afea803b-a952-4833-9364-560db3cb9815

import Mathlib.Tactic.Ring
import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem solution (g : Int) :
    (List.finRange 16 |>.filter (fun i => lncySector i == 0)).length = 2
    ∧ (List.finRange 16 |>.filter (fun i => lncySector i == 1)).length = 2
    ∧ (List.finRange 16 |>.filter (fun i => lncySector i == 2)).length = 8
    ∧ (List.finRange 16 |>.filter (fun i => lncySector i == 3)).length = 4
    ∧ (1 * (1 - g) ^ 2 + (1 - g) ^ 2 * (-1) = 0)
    ∧ ((1 : Int) * 1 + 1 * (-1) = 0) := by
  refine ⟨by decide, by decide, by decide, by decide, by ring, by norm_num⟩

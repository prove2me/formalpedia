-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.total_reflectXAt_snd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:33:49.37594+00:00
-- url     : https://prove2.me/submissions/2240c680-1f6d-4a7d-8efd-7a23db864b3d

import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
import Theorems.hex_e8.hex_da.Thm_SquareMaximality_ClosedWalk_stepAt_reflectXAt_snd
import Theorems.hex_30.hex_82.Thm_SquareMaximality_ClosedWalk_position_snd_eq_sum

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n σ : ℕ} (ω : Word n) :
    (total (reflectXAt σ ω)).2 = (total ω).2 := by
  calc
    (total (reflectXAt σ ω)).2 =
        ∑ j ∈ Finset.range n, (stepAt (reflectXAt σ ω) j).2 := by
      rw [← position_snd_eq_sum, position_length]
    _ = ∑ j ∈ Finset.range n, (stepAt ω j).2 := by
      apply Finset.sum_congr rfl
      intro j _
      exact stepAt_reflectXAt_snd ω
    _ = (total ω).2 := by rw [← position_snd_eq_sum, position_length]
end SquareMaximality.ClosedWalk

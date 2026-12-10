-- Prove2me | solution 1 for Golovanov2026ParallelSum.raw_hua_square_root
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:11:08.66964+00:00
-- url     : https://prove2.me/submissions/58b13919-f313-4dc6-be4c-50072f05aae1

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib
open Golovanov2026ParallelSum

open Matrix

theorem solution {R : Type*} [Ring R] (h2 : IsUnit (2 : R)) (b b' : R)
    (hb : b * b' = 1) (hb' : b' * b = 1) (a t : R) :
    (t = a - a * b * a ↔ (1 - 2 * (b * a)) ^ 2 = 1 - 4 * (b * t)) ∧
      b' * (1 - (1 - 2 * (b * a))) = 2 * a ∧
      1 - 2 * (b * (b' - a)) = -(1 - 2 * (b * a)) ∧
      (t = a - a * b * a → (b * a) * (b * t) = (b * t) * (b * a)) := by
  refine ⟨⟨fun ht => ?_, fun h => ?_⟩, ?_, ?_, fun ht => ?_⟩
  · subst ht; noncomm_ring
  · have h4 : (4 : R) * (b * t) = 4 * (b * (a - a * b * a)) := by
      calc (4 : R) * (b * t) = 1 - (1 - 4 * (b * t)) := by noncomm_ring
        _ = 1 - (1 - 2 * (b * a)) ^ 2 := by rw [h]
        _ = _ := by noncomm_ring
    have h4u : IsUnit (4 : R) := by
      have := h2.mul h2; norm_num at this; exact this
    have h5 := h4u.mul_left_cancel h4
    calc t = b' * b * t := by rw [hb', one_mul]
      _ = b' * (b * t) := mul_assoc _ _ _
      _ = b' * (b * (a - a * b * a)) := by rw [h5]
      _ = a - a * b * a := by rw [← mul_assoc, hb', one_mul]
  · calc b' * (1 - (1 - 2 * (b * a))) = 2 * (b' * b * a) := by noncomm_ring
      _ = 2 * a := by rw [hb', one_mul]
  · calc 1 - 2 * (b * (b' - a)) = 1 - 2 * (b * b') + 2 * (b * a) := by noncomm_ring
      _ = _ := by rw [hb]; noncomm_ring
  · subst ht; noncomm_ring



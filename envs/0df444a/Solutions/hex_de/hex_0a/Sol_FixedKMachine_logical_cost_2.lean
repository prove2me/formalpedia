-- Prove2me | solution 2 for FixedKMachine.logical_cost
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:05.57992+00:00
-- url     : https://prove2.me/submissions/8be245b4-e698-4f2a-a61c-22dc647ab54b

import Mathlib
open MeasureTheory Set
theorem solution (H N : Prop) (hRH : H → ¬N) :
    (N → H) ↔ ¬N := by
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> try omega <;> try linarith <;> try grind)
  | grind
  | aesop

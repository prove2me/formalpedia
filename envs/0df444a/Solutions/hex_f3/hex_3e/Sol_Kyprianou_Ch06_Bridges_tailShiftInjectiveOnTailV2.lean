-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailShiftInjectiveOnTailV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:48:11.349157+00:00
-- url     : https://prove2.me/submissions/b71c81bb-ec4e-4269-9ed0-0830c37751e5

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem solution (s : NNReal) :
    Set.InjOn (fun a : NNReal × Nat => (a.1 - s, a.2)) {a | s < a.1} := by
  intro a ha b hb hab
  simp only [Set.mem_ofPred_eq] at ha hb
  simp only at hab
  obtain ⟨h1, h2⟩ := Prod.mk.inj hab
  have ha_le : s ≤ a.1 := le_of_lt ha
  have hb_le : s ≤ b.1 := le_of_lt hb
  have ha_eq : (a.1 - s) + s = a.1 := tsub_add_cancel_of_le ha_le
  have hb_eq : (b.1 - s) + s = b.1 := tsub_add_cancel_of_le hb_le
  have hfst : a.1 = b.1 := by
    calc a.1 = (a.1 - s) + s := ha_eq.symm
    _ = (b.1 - s) + s := by rw [h1]
    _ = b.1 := hb_eq
  have hsnd : a.2 = b.2 := h2
  exact Prod.ext hfst hsnd

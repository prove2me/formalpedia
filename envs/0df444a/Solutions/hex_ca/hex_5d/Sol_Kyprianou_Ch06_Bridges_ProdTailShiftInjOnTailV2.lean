-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdTailShiftInjOnTailV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:26:21.083913+00:00
-- url     : https://prove2.me/submissions/88a4cd01-5365-4c83-ac25-19d90c7647fb

import Mathlib
open scoped NNReal
set_option autoImplicit false

theorem solution (E : Type) (s : NNReal) :
    Set.InjOn (fun a : NNReal × E => (a.1 - s, a.2)) {a | s < a.1} := by
  intro a ha b hb hab
  simp only [Set.mem_ofPred_eq] at ha hb
  simp only [Prod.mk.injEq] at hab
  obtain ⟨h1, h2⟩ := hab
  have ha_le : s ≤ a.1 := le_of_lt ha
  have hb_le : s ≤ b.1 := le_of_lt hb
  have ha_restore : a.1 - s + s = a.1 := tsub_add_cancel_of_le ha_le
  have hb_restore : b.1 - s + s = b.1 := tsub_add_cancel_of_le hb_le
  have hfst : a.1 = b.1 := by
    have h : a.1 - s + s = b.1 - s + s := by rw [h1]
    rw [ha_restore, hb_restore] at h
    exact h
  apply Prod.ext
  · simp [hfst]
  · exact h2

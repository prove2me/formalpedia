-- Prove2me | solution 1 for NewTensor.G_zero_iff_integrability
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T16:27:53.2756+00:00
-- url     : https://prove2.me/submissions/820fc1f3-d4bb-4d2e-8136-69bbce420a29

import Mathlib
import Definitions.hex_04.hex_a9.Def_NewTensor_Defs

open NewTensor

theorem solution (n : ℕ) (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (α β γ : Fin n) (x : Fin n → ℝ) :
    G n g α β γ x = 0 ↔ partialG n g α β γ x = partialG n g β α γ x := by
  unfold G
  exact sub_eq_zero

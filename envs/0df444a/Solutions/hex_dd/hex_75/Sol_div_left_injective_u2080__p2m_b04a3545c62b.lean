-- Prove2me | solution 1 for div_left_injective_u2080__p2m_b04a3545c62b
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T11:11:10.214423+00:00
-- url     : https://prove2.me/submissions/aad2ed1f-3bf9-4af4-9f74-2db27097bb1c

import Mathlib

theorem solution {G₀ : Type*} [CommGroupWithZero G₀] {c : G₀} (hc : c ≠ 0) :
    Function.Injective fun x ↦ x / c := by
  intro x y h
  have h' : x * c = y * c := (div_eq_div_iff hc hc).mp h
  exact mul_right_cancel₀ hc h'

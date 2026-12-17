-- Prove2me | solution 1 for Sublemma.MO.mo_414360
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:31:04.938811+00:00
-- url     : https://prove2.me/submissions/6a6dcd38-3efd-4f48-9063-6eb536ed6c78

import Mathlib

set_option autoImplicit false


theorem solution : ∀ (R : Type) [Ring R] [Nontrivial R], (∀ u : Rˣ, u = 1) →
    CharP R 2 ∧ Ideal.jacobson (⊥ : Ideal R) = ⊥ := by
  intro R _ _ hu
  have h2 : (2 : R) = 0 := by
    have h1 : (-1 : Rˣ) = 1 := hu _
    have h3 : ((-1 : Rˣ) : R) = ((1 : Rˣ) : R) := by rw [h1]
    simp only [Units.val_neg, Units.val_one] at h3
    calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 - (-1) := by rw [sub_neg_eq_add]
      _ = 0 := by rw [h3]; simp
  refine ⟨CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2, ?_⟩
  refine le_antisymm ?_ bot_le
  intro x hx
  rw [Ideal.mem_jacobson_iff] at hx
  rw [Ideal.mem_bot]
  -- every 1 + y x is a unit
  have key : ∀ y : R, ∃ z, z * (1 + y * x) = 1 := by
    intro y
    obtain ⟨z, hz⟩ := hx (-y)
    refine ⟨z, ?_⟩
    simp only [Ideal.mem_bot] at hz
    have : z * (1 + y * x) = z * (-y) * x + z := by
      have : z * (-y) * x = -(z * y * x) := by noncomm_ring
      rw [this]
      have h2' : z * (1 + y * x) = z + z * y * x := by noncomm_ring
      rw [h2']
      -- over characteristic 2, -a = a
      have hneg : ∀ a : R, -a = a := fun a => by
        have : a + a = 0 := by
          calc a + a = 2 * a := by rw [two_mul]
            _ = 0 := by rw [h2, zero_mul]
        exact neg_eq_of_add_eq_zero_right this
      rw [hneg, add_comm]
    rw [this]
    have := hz
    calc z * (-y) * x + z = z * (-y) * x + z - 1 + 1 := by abel
      _ = 1 := by rw [hz]; simp
  obtain ⟨z, hz⟩ := key 1
  have hz1 : z * (1 + x) = 1 := by simpa using hz
  have hzz : 1 + (-(z * 1)) * x = z := by
    have : z + z * x = 1 := by
      have : z * (1 + x) = z + z * x := by noncomm_ring
      rw [← this]; exact hz1
    calc 1 + (-(z * 1)) * x = 1 - z * x := by noncomm_ring
      _ = z := by rw [← this]; abel
  obtain ⟨w, hw⟩ := key (-(z * 1))
  rw [hzz] at hw
  have hwx : w = 1 + x := by
    calc w = w * (z * (1 + x)) := by rw [hz1, mul_one]
      _ = (w * z) * (1 + x) := by rw [mul_assoc]
      _ = 1 + x := by rw [hw, one_mul]
  have hz2 : (1 + x) * z = 1 := by rw [← hwx]; exact hw
  have hunit := hu ⟨1 + x, z, hz2, hz1⟩
  have : (1 + x : R) = 1 := congrArg Units.val hunit
  simpa using this

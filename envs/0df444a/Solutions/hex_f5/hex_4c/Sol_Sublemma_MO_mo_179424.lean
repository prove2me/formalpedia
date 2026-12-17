-- Prove2me | solution 1 for Sublemma.MO.mo_179424
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:40:35.297675+00:00
-- url     : https://prove2.me/submissions/6461c37a-051b-46e7-a92c-42166c9c82b7

import Mathlib
import Definitions.hex_0b.hex_e3.Def_Sublemma_Rem_mo_179424

set_option autoImplicit false

open Problem

open Problem

theorem solution : ∀ p : ℕ, Nat.Prime p → (points p).card = p ∧
    (∀ z ∈ points p, z.1 < p ∧ z.2 < p) ∧
    (∀ a ∈ points p, ∀ b ∈ points p, ∀ c ∈ points p,
      a ≠ b → b ≠ c → c ≠ a →
      (a.1 : ℤ) * ((b.2 : ℤ) - c.2) + (b.1 : ℤ) * ((c.2 : ℤ) - a.2) +
        (c.1 : ℤ) * ((a.2 : ℤ) - b.2) ≠ 0) := by
  intro p hp
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  constructor
  · unfold points
    rw [Finset.card_image_iff.mpr]
    · simp
    · intro x hx y hy hxy
      exact congrArg Prod.fst hxy
  constructor
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨Finset.mem_range.mp hx, Nat.mod_lt _ hp.pos⟩
  · intro a ha b hb c hc hab hbc hca hdet
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
    have hxy : x ≠ y := by intro h; apply hab; simp [h]
    have hyz : y ≠ z := by intro h; apply hbc; simp [h]
    have hzx : z ≠ x := by intro h; apply hca; simp [h]
    have hxy' : (x : ZMod p) ≠ y := by
      intro h
      have hh := (ZMod.natCast_eq_natCast_iff' x y p).mp h
      simp [Nat.mod_eq_of_lt (Finset.mem_range.mp hx), Nat.mod_eq_of_lt (Finset.mem_range.mp hy)] at hh
      exact hxy hh
    have hyz' : (y : ZMod p) ≠ z := by
      intro h
      have hh := (ZMod.natCast_eq_natCast_iff' y z p).mp h
      simp [Nat.mod_eq_of_lt (Finset.mem_range.mp hy), Nat.mod_eq_of_lt (Finset.mem_range.mp hz)] at hh
      exact hyz hh
    have hzx' : (z : ZMod p) ≠ x := by
      intro h
      have hh := (ZMod.natCast_eq_natCast_iff' z x p).mp h
      simp [Nat.mod_eq_of_lt (Finset.mem_range.mp hz), Nat.mod_eq_of_lt (Finset.mem_range.mp hx)] at hh
      exact hzx hh
    have hmod : (x : ZMod p) * ((y : ZMod p)^2 - (z : ZMod p)^2) +
        (y : ZMod p) * ((z : ZMod p)^2 - (x : ZMod p)^2) +
        (z : ZMod p) * ((x : ZMod p)^2 - (y : ZMod p)^2) = 0 := by
      have hh := congrArg (fun t : ℤ => (t : ZMod p)) hdet
      simpa using hh
    have hfact : ((x : ZMod p) - y) * ((y : ZMod p) - z) * ((z : ZMod p) - x) = 0 := by
      linear_combination hmod
    exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxy') (sub_ne_zero.mpr hyz')) (sub_ne_zero.mpr hzx')) hfact

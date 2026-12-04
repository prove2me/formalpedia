-- Prove2me | solution 1 for RomanivSagan2026.sreg_char
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T16:58:14.009053+00:00
-- url     : https://prove2.me/submissions/876012d2-34a0-4799-95a8-b98d3b808947

import Definitions.hex_35.hex_2f.Def_RomanivSagan2026_Defs
import Mathlib

open RomanivSagan2026

theorem solution {R : Type*} [Ring R] (r : R) :
    IsStronglyRegular r ↔
      ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ e * u = u * e ∧ r = e * u := by
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hyx : y * r = r * x := by
      calc y * r = y * (r * r * x) := by rw [hx]
        _ = y * (r * r) * x := by simp only [mul_assoc]
        _ = r * x := by rw [hy]
    have hrxr : r * x * r = r := by rw [← hyx, mul_assoc, hy]
    have her : r * x * r = r := hrxr
    have hre : r * (r * x) = r := by rw [← mul_assoc, hx]
    have hee : r * x * (r * x) = r * x := by rw [← mul_assoc, hrxr]
    have hsr : r * x * x * r = r * x := by
      calc r * x * x * r = r * x * (x * r) := by simp only [mul_assoc]
        _ = y * r * (x * r) := by rw [hyx]
        _ = y * (r * x * r) := by simp only [mul_assoc]
        _ = y * r := by rw [hrxr]
        _ = r * x := hyx
    have hrs : r * (r * x * x) = r * x := by rw [← mul_assoc, ← mul_assoc, hx]
    have hes : r * x * (r * x * x) = r * x * x := by
      rw [← mul_assoc, hee]
    have hse : r * x * x * (r * x) = r * x * x := by
      rw [← mul_assoc, hsr]
    set e := r * x with he_def
    set s := r * x * x with hs_def
    have hu1 : (r + 1 - e) * (s + 1 - e) = 1 := by
      simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, hrs, hre, hes, hee]
      abel
    have hu2 : (s + 1 - e) * (r + 1 - e) = 1 := by
      simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, hsr, hse, her, hee]
      abel
    have heu : e * (r + 1 - e) = r := by
      simp only [mul_add, mul_sub, mul_one, her, hee]
      abel
    have hue : (r + 1 - e) * e = r := by
      simp only [add_mul, sub_mul, one_mul, hre, hee]
      abel
    refine ⟨e, r + 1 - e, hee, ⟨⟨r + 1 - e, s + 1 - e, hu1, hu2⟩, rfl⟩, ?_, heu.symm⟩
    rw [heu, hue]
  · rintro ⟨e, u, he, hu, hc, rfl⟩
    have h1 := hu.mul_val_inv
    have h2 := hu.val_inv_mul
    have hee : e * e = e := he.eq
    refine ⟨⟨↑hu.unit⁻¹, ?_⟩, ⟨↑hu.unit⁻¹, ?_⟩⟩
    · calc e * u * (e * u) * ↑hu.unit⁻¹ = e * u * e * (u * ↑hu.unit⁻¹) := by
            simp only [mul_assoc]
        _ = e * (u * e) := by rw [h1, mul_one, mul_assoc]
        _ = e * u := by rw [← hc, ← mul_assoc, hee]
    · calc ↑hu.unit⁻¹ * (e * u * (e * u)) = ↑hu.unit⁻¹ * (u * e) * (e * u) := by
            rw [hc]; simp only [mul_assoc]
        _ = e * u := by rw [← mul_assoc ↑hu.unit⁻¹ u e, h2, one_mul, ← mul_assoc, hee]

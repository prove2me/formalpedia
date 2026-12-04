-- Prove2me | solution 1 for RomanivSagan2026.hierarchy
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T20:10:31.570503+00:00
-- url     : https://prove2.me/submissions/03b8c87b-bcca-4f47-9d78-63789b85851b

import Definitions.hex_35.hex_2f.Def_RomanivSagan2026_Defs
import Mathlib

open RomanivSagan2026

theorem sreg_imp_ureg {R : Type*} [Ring R] (r : R) (h : IsStronglyRegular r) :
    IsUnitRegular r := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := h
  have hyx : y * r = r * x := by
    calc y * r = y * (r * r * x) := by rw [hx]
      _ = y * (r * r) * x := by simp only [mul_assoc]
      _ = r * x := by rw [hy]
  have hrxr : r * x * r = r := by rw [← hyx, mul_assoc, hy]
  have hre : r * (r * x) = r := by rw [← mul_assoc, hx]
  have hee : r * x * (r * x) = r * x := by rw [← mul_assoc, hrxr]
  have hsr : r * x * x * r = r * x := by
    calc r * x * x * r = r * x * (x * r) := by simp only [mul_assoc]
      _ = y * r * (x * r) := by rw [hyx]
      _ = y * (r * x * r) := by simp only [mul_assoc]
      _ = y * r := by rw [hrxr]
      _ = r * x := hyx
  have hrs : r * (r * x * x) = r * x := by rw [← mul_assoc, ← mul_assoc, hx]
  have hes : r * x * (r * x * x) = r * x * x := by rw [← mul_assoc, hee]
  have hse : r * x * x * (r * x) = r * x * x := by rw [← mul_assoc, hsr]
  set e := r * x with he_def
  set s := r * x * x with hs_def
  have hu1 : (r + 1 - e) * (s + 1 - e) = 1 := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, hrs, hre, hes, hee]
    abel
  have hu2 : (s + 1 - e) * (r + 1 - e) = 1 := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, hsr, hse, hrxr, hee]
    abel
  have heu : e * (r + 1 - e) = r := by
    simp only [mul_add, mul_sub, mul_one, hrxr, hee]
    abel
  -- r = e * u with u := r + 1 - e a unit, so r * u⁻¹ * r = e * e * u = r
  refine ⟨s + 1 - e, ⟨⟨s + 1 - e, r + 1 - e, hu2, hu1⟩, rfl⟩, ?_⟩
  calc r * (s + 1 - e) * r = e * (r + 1 - e) * (s + 1 - e) * r := by rw [heu]
    _ = e * ((r + 1 - e) * (s + 1 - e)) * r := by simp only [mul_assoc]
    _ = r := by rw [hu1, mul_one, hrxr]

theorem solution {R : Type*} [Ring R] (a : R) :
    (RomanivSagan2026.IsStronglyClean a → RomanivSagan2026.IsSClearSR a) ∧
    (RomanivSagan2026.IsStrongly2Good a → RomanivSagan2026.IsSClearSR a) ∧
    (RomanivSagan2026.IsSClearSR a → RomanivSagan2026.IsSClearUR a) ∧
    (RomanivSagan2026.IsSClearUR a → RomanivSagan2026.IsClear a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨e, v, he, hv, ha, hc⟩
    have hee : e * e = e := he.eq
    exact ⟨e, v, ⟨⟨e, by rw [hee, hee]⟩, ⟨e, by rw [hee, hee]⟩⟩, hv, ha, hc⟩
  · rintro ⟨u, v, hu, hv, ha, hc⟩
    refine ⟨u, v, ⟨⟨↑hu.unit⁻¹, ?_⟩, ⟨↑hu.unit⁻¹, ?_⟩⟩, hv, ha, hc⟩
    · rw [mul_assoc, hu.mul_val_inv, mul_one]
    · rw [← mul_assoc, hu.val_inv_mul, one_mul]
  · rintro ⟨r, v, hr, hv, ha, hc⟩
    exact ⟨r, v, sreg_imp_ureg r hr, hv, ha, hc⟩
  · rintro ⟨r, u, hr, hu, ha, -⟩
    exact ⟨r, u, hr, hu, ha⟩

-- Prove2me | solution 1 for RecoveryStorage3SUM.Variant.asymp_roots
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:31:33.335059+00:00
-- url     : https://prove2.me/submissions/626feb4d-5cb4-4131-9b8a-f074a44a5da3

import Mathlib
import Definitions.hex_4b.hex_c9.Def_RecoveryStorage3SUM_VSpec

set_option autoImplicit false

open RecoveryStorage3SUM.Variant

namespace RS3_F4R

lemma iroot_spec (x v : ℕ) (hv : 1 ≤ v) : iroot x v ^ v ≤ x ∧ x < (iroot x v + 1) ^ v := by
  unfold iroot
  constructor
  · exact Nat.findGreatest_spec (P := fun r => r ^ v ≤ x) (m := 0) (Nat.zero_le _)
      (by simp [zero_pow (by omega : v ≠ 0)])
  · by_contra h
    push Not at h
    by_cases hle : Nat.findGreatest (fun r => r ^ v ≤ x) x + 1 ≤ x
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle h
    · push Not at hle
      have : Nat.findGreatest (fun r => r ^ v ≤ x) x + 1 ≤
          (Nat.findGreatest (fun r => r ^ v ≤ x) x + 1) ^ v := Nat.le_self_pow (by omega) _
      omega

lemma rootP_real (n u v : ℕ) (hv : 1 ≤ v) :
    (rootP n u v : ℝ) ≤ (n : ℝ) ^ ((u : ℝ) / (v : ℝ)) ∧
      (n : ℝ) ^ ((u : ℝ) / (v : ℝ)) < (rootP n u v : ℝ) + 1 := by
  obtain ⟨h1, h2⟩ := iroot_spec (n ^ u) v hv
  have hy : ((n : ℝ) ^ ((u : ℝ) / (v : ℝ))) ^ v = (n : ℝ) ^ u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      div_mul_cancel₀ _ (by have : (0:ℝ) < v := by exact_mod_cast hv
                            exact this.ne'), Real.rpow_natCast]
  have hy0 : 0 ≤ (n : ℝ) ^ ((u : ℝ) / (v : ℝ)) := by positivity
  have hv0 : v ≠ 0 := by omega
  unfold rootP
  constructor
  · rw [← pow_le_pow_iff_left₀ (by positivity) hy0 hv0, hy]; exact_mod_cast h1
  · rw [← pow_lt_pow_iff_left₀ hy0 (by positivity) hv0, hy]; exact_mod_cast h2

lemma rootP_ge (n u v : ℕ) (hv : 1 ≤ v) (h1 : 1 ≤ (n : ℝ) ^ ((u : ℝ) / (v : ℝ))) :
    (1 : ℝ) ≤ rootP n u v ∧ (n : ℝ) ^ ((u : ℝ) / (v : ℝ)) ≤ 2 * rootP n u v := by
  obtain ⟨h1', h2'⟩ := rootP_real n u v hv
  have h0 : (0 : ℝ) < rootP n u v := by linarith
  have h0' : 0 < rootP n u v := by exact_mod_cast h0
  have h1r : (1 : ℝ) ≤ rootP n u v := by exact_mod_cast h0'
  exact ⟨h1r, by linarith⟩

end RS3_F4R

open RS3_F4R in
theorem solution (a c n : ℕ) (hc : 0 < c) (hac : 2 * a ≤ c) (hn : 1 ≤ n) :
    (1 : ℝ) ≤ rootP n (c - 2 * a) (2 * c) ∧ (rootP n (c - 2 * a) (2 * c) : ℝ) ≤ n ∧
    (n : ℝ) ≤ 4 * (rootP n (c - 2 * a) (2 * c) : ℝ) * (rootP n (c + 2 * a) (2 * c) : ℝ) ∧
    (n : ℝ) * (rootP n (c + 2 * a) (2 * c) : ℝ) ≤ 2 * (rootP n (3 * c + 2 * a) (2 * c) : ℝ) ∧
    (n : ℝ) ≤ 2 * (rootP n (3 * c + 2 * a) (2 * c) : ℝ) ∧
    (n : ℝ) ^ 2 ≤ 4 * (rootP n (c - 2 * a) (2 * c) : ℝ) * (rootP n (3 * c + 2 * a) (2 * c) : ℝ) ∧
    (rootP n (3 * c + 2 * a) (2 * c) : ℝ) ≤ (n : ℝ) ^ 2 := by
  have hv : 1 ≤ 2 * c := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have haR : (2 : ℝ) * a ≤ c := by exact_mod_cast hac
  have hsub : ((c - 2 * a : ℕ) : ℝ) = (c : ℝ) - 2 * a := by rw [Nat.cast_sub hac]; push_cast; ring
  obtain ⟨a1, b1⟩ := rootP_real n (c - 2 * a) (2 * c) hv
  obtain ⟨a2, b2⟩ := rootP_real n (c + 2 * a) (2 * c) hv
  obtain ⟨a3, b3⟩ := rootP_real n (3 * c + 2 * a) (2 * c) hv
  set e1 : ℝ := ((c - 2 * a : ℕ) : ℝ) / ((2 * c : ℕ) : ℝ) with he1
  set e2 : ℝ := ((c + 2 * a : ℕ) : ℝ) / ((2 * c : ℕ) : ℝ) with he2
  set e3 : ℝ := ((3 * c + 2 * a : ℕ) : ℝ) / ((2 * c : ℕ) : ℝ) with he3
  have h12 : e1 + e2 = 1 := by
    rw [he1, he2, hsub]; push_cast; field_simp; ring
  have h13 : e1 + e3 = 2 := by
    rw [he1, he3, hsub]; push_cast; field_simp; ring
  have he1nn : 0 ≤ e1 := by positivity
  have he1le : e1 ≤ 1 := by
    rw [he1, div_le_one (by positivity), hsub]; push_cast; linarith
  set x := (n : ℝ) ^ e1 with hx
  set y2 := (n : ℝ) ^ e2 with hy2
  set y3 := (n : ℝ) ^ e3 with hy3
  have hx1 : 1 ≤ x := Real.one_le_rpow hnR he1nn
  have hxn : x ≤ n := by simpa using Real.rpow_le_rpow_of_exponent_le hnR he1le
  have hx2 : x * y2 = n := by rw [hx, hy2, ← Real.rpow_add hn0, h12, Real.rpow_one]
  have hx3 : x * y3 = (n : ℝ) ^ 2 := by
    rw [hx, hy3, ← Real.rpow_add hn0, h13]; exact_mod_cast Real.rpow_natCast (n : ℝ) 2
  have hy2nn : 0 ≤ y2 := by positivity
  have hy3nn : 0 ≤ y3 := by positivity
  have hy2ge : 1 ≤ y2 := by nlinarith
  have hy3ge : (n : ℝ) ≤ y3 := by nlinarith
  have hny2 : (n : ℝ) * y2 = y3 := by
    have : x * ((n : ℝ) * y2) = x * y3 := by rw [hx3, ← hx2]; ring
    exact mul_left_cancel₀ (by positivity) this
  obtain ⟨c1, d1⟩ := rootP_ge n (c - 2 * a) (2 * c) hv hx1
  obtain ⟨c2, d2⟩ := rootP_ge n (c + 2 * a) (2 * c) hv hy2ge
  obtain ⟨c3, d3⟩ := rootP_ge n (3 * c + 2 * a) (2 * c) hv (by linarith)
  refine ⟨c1, by linarith, ?_, ?_, by linarith, ?_, ?_⟩
  · rw [← hx2]; nlinarith
  · nlinarith
  · rw [← hx3]; nlinarith
  · nlinarith

-- Prove2me | solution 1 for ThreePrimes.norm_logPrim_succ_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:22:19.335019+00:00
-- url     : https://prove2.me/submissions/f5351f65-15e2-4905-b96c-0e8075f59ac9

import Mathlib
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod
import Definitions.hex_fc.hex_25.Def_TP_ThreePrimes_ZetaLogSeries
import Theorems.hex_75.hex_26.Thm_ElliottHalberstam_norm_logPowCpow_sub_le

section
open Finset Filter Topology

namespace ThreePrimes

open ElliottHalberstam

theorem hasDerivAt_cpow_one_sub {s : ℂ} {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ (1 - s)) ((1 - s) * (u : ℂ) ^ (-s)) u := by
  have h := ((hasDerivAt_id (u : ℂ)).cpow_const (c := 1 - s)
    (Or.inl (by simpa using hu))).comp_ofReal
  simp only [id_eq, mul_one] at h
  rwa [show (1 : ℂ) - s - 1 = -s by ring] at h

theorem cpow_one_sub_eq {s : ℂ} {u : ℝ} (hu : 0 < u) :
    (u : ℂ) ^ (1 - s) = (u : ℂ) * (u : ℂ) ^ (-s) := by
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  rw [sub_eq_add_neg, Complex.cpow_add _ _ hu', Complex.cpow_one]

theorem hasDerivAt_logPrim {s : ℂ} (hs1 : s ≠ 1) (j : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (logPrim s j) (logPowCpow j s u) u := by
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs1)
  induction j with
  | zero =>
    have h := (hasDerivAt_cpow_one_sub (s := s) hu).div_const (1 - s)
    have e : (1 - s) * (u : ℂ) ^ (-s) / (1 - s) = logPowCpow 0 s u := by
      rw [logPowCpow, pow_zero, one_mul]; field_simp
    rw [e] at h
    exact h
  | succ j ih =>
    have hl : HasDerivAt (fun y : ℝ ↦ ((Real.log y : ℝ) : ℂ) ^ (j + 1))
        (((j + 1 : ℕ) : ℂ) * ((Real.log u : ℝ) : ℂ) ^ j * ((u⁻¹ : ℝ) : ℂ)) u := by
      have := ((Real.hasDerivAt_log hu.ne').ofReal_comp).fun_pow (j + 1)
      simpa using this
    have h := ((hl.mul (hasDerivAt_cpow_one_sub (s := s) hu)).div_const (1 - s)).sub
      (ih.const_mul (((j + 1 : ℕ) : ℂ) / (1 - s)))
    have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    have e : (((j + 1 : ℕ) : ℂ) * ((Real.log u : ℝ) : ℂ) ^ j * ((u⁻¹ : ℝ) : ℂ) *
          (u : ℂ) ^ (1 - s) + ((Real.log u : ℝ) : ℂ) ^ (j + 1) * ((1 - s) * (u : ℂ) ^ (-s))) /
          (1 - s) - ((j + 1 : ℕ) : ℂ) / (1 - s) * logPowCpow j s u =
        logPowCpow (j + 1) s u := by
      rw [cpow_one_sub_eq hu, logPowCpow, logPowCpow]
      push_cast
      field_simp
      ring
    rw [e] at h
    exact h

end ThreePrimes
end

open Finset Filter Topology
open ThreePrimes
open ElliottHalberstam
theorem solution {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) (j : ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    ‖logPrim s j ((n : ℝ) + 1) - logPrim s j n - logPowCpow j s n‖ ≤
      (j + ‖s‖) * (2 + Real.log n) ^ j / (n : ℝ) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set Lc : ℝ := (j + ‖s‖) * (2 + Real.log n) ^ j / (n : ℝ) ^ 2 with hLc
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun u : ℝ ↦ logPrim s j u - (u : ℂ) * logPowCpow j s n) (s := Set.Icc (n : ℝ) (n + 1))
    (C := Lc)
    (fun u hu ↦ ((hasDerivAt_logPrim hs1 j (hn0.trans_le hu.1)).sub
      (((hasDerivAt_id (u : ℂ)).comp_ofReal).mul_const _)).hasDerivWithinAt) ?_
    (convex_Icc _ _) (x := (n : ℝ)) (y := (n : ℝ) + 1) ⟨le_refl _, by linarith⟩
    ⟨by linarith, le_refl _⟩
  · have e : logPrim s j ((n : ℝ) + 1) - logPrim s j n - logPowCpow j s n
        = logPrim s j ((n : ℝ) + 1) - (((n : ℝ) + 1 : ℝ) : ℂ) * logPowCpow j s n
          - (logPrim s j n - ((n : ℝ) : ℂ) * logPowCpow j s n) := by
      push_cast; ring
    rw [e]
    simpa using key
  · intro u hu
    have h := norm_logPowCpow_sub_le j hs hn (x := (n : ℝ)) (y := u) ⟨le_refl _, by linarith⟩ hu
    have hu' : ‖u - (n : ℝ)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]
    have h0 : 0 ≤ Lc := by positivity
    simp only [one_mul] at h ⊢
    exact h.trans (by nlinarith)

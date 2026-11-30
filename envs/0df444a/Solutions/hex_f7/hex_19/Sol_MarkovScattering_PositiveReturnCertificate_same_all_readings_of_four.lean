-- Prove2me | solution 1 for MarkovScattering.PositiveReturnCertificate.same_all_readings_of_four
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:04:09.809374+00:00
-- url     : https://prove2.me/submissions/bdc5e955-1cd2-4663-880e-6efdce65c2be

import Definitions.hex_60.hex_c8.Def_MarkovScattering_PositiveReturnCertificate
import Theorems.hex_5d.hex_6b.Thm_MarkovScattering_PositiveReturnCertificate_probe_mode
import Theorems.hex_e6.hex_c8.Thm_MarkovScattering_PositiveReturnCertificate_supported_at_of_probe_zero
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Four positive settings certify a single visible pole of a finite positive
return spectrum. The spectral representation of reversible returns is the input
to this algebraic theorem. -/

namespace MarkovScattering.PositiveReturnCertificate

open scoped BigOperators

private theorem probe_add (r : ℝ) (f g : ℝ → ℝ) :
    probe r (fun s => f s + g s) = probe r f + probe r g := by unfold probe; ring

private theorem probe_mul (r u : ℝ) (f : ℝ → ℝ) :
    probe r (fun s => u * f s) = u * probe r f := by unfold probe; ring

private theorem probe_const (r a : ℝ) : probe r (fun _ => a) = 0 := by simp [probe]

end MarkovScattering.PositiveReturnCertificate

open MarkovScattering.PositiveReturnCertificate
open scoped BigOperators
theorem solution {ι : Type*} [Fintype ι]
    (r a b d : ℝ) (w c : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, c i < 1) (hr : r < 1)
    (h1 : readout a w c (1/4) = b + d * mode r (1/4))
    (h2 : readout a w c (1/2) = b + d * mode r (1/2))
    (h3 : readout a w c (3/4) = b + d * mode r (3/4))
    (h4 : readout a w c 1 = b + d * mode r 1) :
    ∀ s : ℝ, readout a w c s = b + d * mode r s := by
  have hz : probe r (readout a w c) = 0 := by
    calc
      _ = probe r (fun s => b + d * mode r s) := by unfold probe; rw [h1, h2, h3, h4]
      _ = 0 := by rw [probe_add, probe_const, probe_mul, probe_mode r r hr]; simp
  have hsupport := supported_at_of_probe_zero r a w c hw hc hz
  have collapse (s : ℝ) : readout a w c s = a + (∑ i, w i) * mode r s := by
    unfold readout
    rw [Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : w i = 0
    · simp [h]
    · rw [hsupport i (lt_of_le_of_ne (hw i) (Ne.symm h))]
  have hgap : mode r (1/4) ≠ mode r (1/2) := by
    intro eq
    unfold mode at eq
    have ha : 1 - (1/4 : ℝ)*r ≠ 0 := by linarith
    have hb : 1 - (1/2 : ℝ)*r ≠ 0 := by linarith
    have cross := (div_eq_div_iff ha hb).mp eq
    linarith
  rw [collapse] at h1 h2
  have hprod : ((∑ i, w i) - d) * (mode r (1/4) - mode r (1/2)) = 0 := by linarith only [h1, h2]
  have hweight : (∑ i, w i) = d := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hgap))
  rw [hweight] at h1
  have hoff : a = b := by linarith only [h1]
  intro s
  rw [collapse, hweight, hoff]

-- Prove2me | solution 1 for MarkovScattering.PositiveReturnCertificate.supported_at_of_probe_zero
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:03:22.678453+00:00
-- url     : https://prove2.me/submissions/a942bd9e-48b3-4234-8217-3fded9ec6580

import Definitions.hex_60.hex_c8.Def_MarkovScattering_PositiveReturnCertificate
import Theorems.hex_5d.hex_6b.Thm_MarkovScattering_PositiveReturnCertificate_probe_mode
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

private theorem probe_sum {ι : Type*} (r : ℝ) (t : Finset ι) (f : ι → ℝ → ℝ) :
    probe r (fun s => ∑ i ∈ t, f i s) = ∑ i ∈ t, probe r (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [probe_const]
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi, probe_add, ih]

private theorem probe_readout {ι : Type*} [Fintype ι] (r a : ℝ) (w c : ι → ℝ) :
    probe r (readout a w c) = ∑ i, w i * probe r (mode (c i)) := by
  unfold readout
  rw [probe_add, probe_const, zero_add, probe_sum]
  simp only [probe_mul]

private theorem probe_nonneg (r c : ℝ) (hc : c < 1) : 0 ≤ probe r (mode c) := by
  have h1 : 0 < 1 - (1/4 : ℝ)*c := by linarith
  have h2 : 0 < 1 - (1/2 : ℝ)*c := by linarith
  have h3 : 0 < 1 - (3/4 : ℝ)*c := by linarith
  have h4 : 0 < 1 - c := by linarith
  rw [probe_mode r c hc]
  positivity

end MarkovScattering.PositiveReturnCertificate

open MarkovScattering.PositiveReturnCertificate
open scoped BigOperators
theorem solution {ι : Type*} [Fintype ι]
    (r a : ℝ) (w c : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, c i < 1)
    (hz : probe r (readout a w c) = 0) :
    ∀ i, 0 < w i → c i = r := by
  rw [probe_readout] at hz
  intro i hi
  have ht := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hw j) (probe_nonneg r (c j) (hc j)))).1 hz i (Finset.mem_univ i)
  have hp := (mul_eq_zero.mp ht).resolve_left (ne_of_gt hi)
  rw [probe_mode r (c i) (hc i)] at hp
  have h1 : 0 < 1 - (1/4 : ℝ) * c i := by linarith [hc i]
  have h2 : 0 < 1 - (1/2 : ℝ) * c i := by linarith [hc i]
  have h3 : 0 < 1 - (3/4 : ℝ) * c i := by linarith [hc i]
  have h4 : 0 < 1 - c i := by linarith [hc i]
  have hn : (c i - r)^2 = 0 :=
    (div_eq_zero_iff.mp hp).resolve_right (ne_of_gt (mul_pos (mul_pos (mul_pos h1 h2) h3) h4))
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hn)

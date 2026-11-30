-- Prove2me | solution 1 for actuarial_e_age_mixture_valid
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T21:12:23.664171+00:00
-- url     : https://prove2.me/submissions/2b4f798a-bf9a-4b3d-b81f-758b7c3af1e3

import Mathlib
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_b0.hex_0a.Def_actuarial_d_mass
import Definitions.hex_bd.hex_63.Def_actuarial_d_valid
import Definitions.hex_92.hex_47.Def_actuarial_d_expect
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_fb.hex_ab.Def_actuarial_e_validLaw
import Definitions.hex_37.hex_ab.Def_actuarial_e_ageMixtureWeightsValid
import Definitions.hex_25.hex_53.Def_actuarial_e_ageMixtureLaw
import Definitions.hex_6a.hex_4f.Def_actuarial_e_spousePayment
import Definitions.hex_ee.hex_cb.Def_actuarial_e_overlapPayment
import Definitions.hex_32.hex_40.Def_actuarial_e_expect

open ActuarialDeathE

open ActuarialDeathE in
theorem ap_expect_add (h : ℕ) (p f g : ℕ → ℕ → ℝ) :
    expect h p (fun i j => f i j + g i j) = expect h p f + expect h p g := by
  unfold expect ActuarialJointD.expect
  simp only [mul_add, Finset.sum_add_distrib]

open ActuarialDeathE in
theorem ap_expect_sum (h n : ℕ) (p : ℕ → ℕ → ℝ) (d : ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ) :
    expect h p (fun i j => ∑ t ∈ Finset.range n, d t * f i j t)
      = ∑ t ∈ Finset.range n, d t * expect h p (fun i j => f i j t) := by
  unfold expect ActuarialJointD.expect
  simp_rw [Finset.mul_sum]
  calc _ = ∑ i ∈ Finset.range (h+1), ∑ t ∈ Finset.range n, ∑ j ∈ Finset.range (h+1),
        p i j * (d t * f i j t) := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring

open ActuarialDeathE in
theorem ap_expect_mix (h a : ℕ) (w : ℕ → ℝ) (laws : ℕ → ℕ → ℕ → ℝ) (f : ℕ → ℕ → ℝ) :
    expect h (ageMixtureLaw h a w laws) f = ∑ k ∈ Finset.range a, w k * expect h (laws k) f := by
  unfold expect ActuarialJointD.expect ageMixtureLaw
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  calc _ = ∑ i ∈ Finset.range (h+1), ∑ k ∈ Finset.range a, ∑ j ∈ Finset.range (h+1),
        w k * laws k i j * f i j := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring

open ActuarialDeathE in
theorem ap_spouse_split (h e r g i j t : ℕ) (a b c inc : ℕ → ℝ) :
    spousePayment h e r g i j t a b c inc false
      = spousePayment h e r g i j t a b c inc true + overlapPayment h r g i j t c inc := by
  unfold spousePayment overlapPayment
  by_cases ht : t < r + g <;> simp [ht] <;> ring

theorem solution (h a : ℕ) (w : ℕ → ℝ) (laws : ℕ → ℕ → ℕ → ℝ) (hw : ageMixtureWeightsValid a w) (hp : ∀ k ∈ Finset.range a, validLaw h (laws k)) : validLaw h (ageMixtureLaw h a w laws) := by
  obtain ⟨hw0, hw1⟩ := hw
  unfold validLaw ActuarialJointD.valid at *
  refine ⟨fun i hi j hj => ?_, ?_⟩
  · unfold ageMixtureLaw
    exact Finset.sum_nonneg fun k hk => mul_nonneg (hw0 k hk) ((hp k hk).1 i hi j hj)
  · have e1 : ActuarialJointD.mass h (ageMixtureLaw h a w laws)
        = ∑ k ∈ Finset.range a, w k * ActuarialJointD.mass h (laws k) := by
      have := ap_expect_mix h a w laws (fun _ _ => 1)
      unfold expect ActuarialJointD.expect at this
      unfold ActuarialJointD.mass
      simpa using this
    rw [e1, ← hw1]
    exact Finset.sum_congr rfl fun k hk => by rw [(hp k hk).2, mul_one]


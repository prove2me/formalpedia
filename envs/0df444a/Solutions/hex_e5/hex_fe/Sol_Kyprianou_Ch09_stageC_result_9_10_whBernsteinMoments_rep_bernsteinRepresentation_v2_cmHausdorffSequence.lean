-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_cmHausdorffSequence
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T13:23:53.567367+00:00
-- url     : https://prove2.me/submissions/eb96154a-5f65-4f9d-b3f8-c8f8cbc1aeab

import Mathlib
import Definitions.hex_42.hex_7b.Def_StochasticOrders_LaplaceTransform_CompletelyMonotone
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

/-- The Hausdorff difference sum `∑ i, (-1)^i C(j,i) g (x + i)`. -/
noncomputable def hsum (j : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * g (x + i)

theorem hsum_zero (g : ℝ → ℝ) (x : ℝ) : hsum 0 g x = g x := by
  simp [hsum]

theorem hsum_neg (j : ℕ) (g : ℝ → ℝ) (x : ℝ) : hsum j (-g) x = - hsum j g x := by
  simp only [hsum, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

theorem hsum_succ_sub (j : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    hsum (j + 1) g x = hsum j g x - hsum j g (x + 1) := by
  have step1 : ∀ i : ℕ, (-1 : ℝ) ^ (i + 1) * ((j + 1).choose (i + 1) : ℝ) * g (x + (i + 1))
      = (-1) * ((-1 : ℝ) ^ i * (j.choose i : ℝ) * g ((x + 1) + i))
        + (-1) * ((-1 : ℝ) ^ i * (j.choose (i + 1) : ℝ) * g (x + (i + 1))) := by
    intro i
    rw [Nat.choose_succ_succ]
    push_cast
    have hx : x + ((i : ℝ) + 1) = (x + 1) + (i : ℝ) := by ring
    rw [hx]
    ring
  have step2 : ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ (i + 1) * ((j + 1).choose (i + 1) : ℝ) * g (x + (i + 1))
      = - hsum j g (x + 1) + (hsum j g x - g x) := by
    rw [Finset.sum_congr rfl (fun i _ => step1 i), Finset.sum_add_distrib]
    have hA : ∑ i ∈ Finset.range (j + 1), (-1) * ((-1 : ℝ) ^ i * (j.choose i : ℝ) * g ((x + 1) + i))
        = - hsum j g (x + 1) := by
      rw [← Finset.mul_sum]
      simp [hsum]
    have hB : ∑ i ∈ Finset.range (j + 1), (-1) * ((-1 : ℝ) ^ i * (j.choose (i + 1) : ℝ) * g (x + (i + 1)))
        = hsum j g x - g x := by
      have hB1 : ∀ i : ℕ, (-1) * ((-1 : ℝ) ^ i * (j.choose (i + 1) : ℝ) * g (x + (i + 1)))
          = (-1 : ℝ) ^ (i + 1) * (j.choose (i + 1) : ℝ) * g (x + (i + 1)) := by
        intro i; ring
      rw [Finset.sum_congr rfl (fun i _ => hB1 i)]
      have hB2 : ∑ i ∈ Finset.range (j + 2), (-1 : ℝ) ^ i * (j.choose i : ℝ) * g (x + i) = hsum j g x := by
        rw [Finset.sum_range_succ]
        have hz : (j.choose (j + 1) : ℝ) = 0 := by
          rw [Nat.choose_eq_zero_of_lt (by omega : j < j + 1)]; simp
        rw [hz]; simp [hsum]
      rw [Finset.sum_range_succ'] at hB2
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.cast_zero,
        Nat.cast_add, add_zero] at hB2
      linarith [hB2]
    rw [hA, hB]
  have step3 : hsum (j + 1) g x
      = g x + ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ (i + 1) * ((j + 1).choose (i + 1) : ℝ) * g (x + (i + 1)) := by
    rw [hsum, Finset.sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero,
      Nat.cast_add, add_zero]
    exact add_comm _ _
  rw [step3, step2]
  ring

theorem contDiff_hsum {j : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (hsum j g) := by
  show ContDiff ℝ (⊤ : ℕ∞) fun x => ∑ i ∈ Finset.range (j + 1),
    (-1 : ℝ) ^ i * (j.choose i : ℝ) * g (x + (i : ℝ))
  apply ContDiff.sum
  intro i _
  exact contDiff_const.mul (hg.comp (contDiff_id.add contDiff_const))

theorem deriv_hsum {j : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : ℝ) :
    deriv (hsum j g) x = hsum j (deriv g) x := by
  have hdiff : Differentiable ℝ g := hg.differentiable (by simp)
  have hterm : ∀ i : ℕ, deriv (fun y : ℝ => g (y + (i : ℝ))) x
      = deriv g (x + (i : ℝ)) := by
    intro i
    have h1 : HasDerivAt (fun y : ℝ => y + (i : ℝ)) 1 x := by
      simpa using (hasDerivAt_id x).add_const (i : ℝ)
    have h2 : HasDerivAt (fun y : ℝ => g (y + (i : ℝ))) (deriv g (x + (i : ℝ)) * 1) x :=
      (hdiff.differentiableAt.hasDerivAt).comp x h1
    rw [mul_one] at h2
    exact h2.deriv
  have hda : ∀ i : ℕ, DifferentiableAt ℝ (fun y : ℝ => g (y + (i : ℝ))) x := by
    intro i
    have h1 : HasDerivAt (fun y : ℝ => y + (i : ℝ)) 1 x := by
      simpa using (hasDerivAt_id x).add_const (i : ℝ)
    have h2 : HasDerivAt (fun y : ℝ => g (y + (i : ℝ))) (deriv g (x + (i : ℝ)) * 1) x :=
      (hdiff.differentiableAt.hasDerivAt).comp x h1
    exact h2.differentiableAt
  have hd : ∀ i ∈ Finset.range (j + 1), DifferentiableAt ℝ
      (fun y : ℝ => (-1 : ℝ) ^ i * (j.choose i : ℝ) * g (y + (i : ℝ))) x := by
    intro i _
    apply DifferentiableAt.const_mul
    exact hda i
  show deriv (fun y => ∑ i ∈ Finset.range (j + 1),
      (-1 : ℝ) ^ i * (j.choose i : ℝ) * g (y + (i : ℝ))) x =
    ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * deriv g (x + (i : ℝ))
  rw [deriv_fun_sum hd]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [deriv_const_mul _ (hda i), hterm i]

theorem iteratedDeriv_neg (n : ℕ) (g : ℝ → ℝ) :
    iteratedDeriv n (-g) = - iteratedDeriv n g := by
  induction n with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    funext x
    have e1 : iteratedDeriv (n + 1) (-g) x = deriv (iteratedDeriv n (-g)) x := by
      rw [iteratedDeriv_succ]
    have e2 : iteratedDeriv (n + 1) g x = deriv (iteratedDeriv n g) x := by
      rw [iteratedDeriv_succ]
    rw [e1, Pi.neg_apply, e2, ih, deriv.neg]

theorem cm_neg_deriv {f : ℝ → ℝ}
    (hf : StochasticOrders.LaplaceTransform.CompletelyMonotone f) :
    StochasticOrders.LaplaceTransform.CompletelyMonotone (- deriv f) := by
  obtain ⟨hcd, hsign⟩ := hf
  constructor
  · exact ((contDiff_infty_iff_deriv.mp hcd).2).neg
  · intro n x hx
    have h1 : iteratedDeriv n (- deriv f) x = - iteratedDeriv (n + 1) f x := by
      rw [iteratedDeriv_neg, iteratedDeriv_succ', Pi.neg_apply]
    rw [h1]
    have h2 := hsign (n + 1) x hx
    have : (-1 : ℝ) ^ n * (- iteratedDeriv (n + 1) f x) = (-1 : ℝ) ^ (n + 1) * iteratedDeriv (n + 1) f x := by
      rw [pow_succ]; ring
    rw [this]; exact h2

theorem hsum_nonneg : ∀ (j : ℕ) (g : ℝ → ℝ),
    StochasticOrders.LaplaceTransform.CompletelyMonotone g →
    ∀ x : ℝ, 0 < x → 0 ≤ hsum j g x := by
  intro j
  induction j with
  | zero =>
    intro g hg x hx
    rw [hsum_zero]
    have h0 := hg.2 0 x hx
    simpa [iteratedDeriv_zero] using h0
  | succ j ih =>
    intro g hg x hx
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (hsum j g) := contDiff_hsum hg.1
    have hftc : hsum j g (x + 1) - hsum j g x
        = ∫ t in (0 : ℝ)..1, hsum j (deriv g) (x + t) := by
      have e1 : ∫ t in (0 : ℝ)..1, hsum j (deriv g) (x + t)
          = ∫ t in x..(x + 1), hsum j (deriv g) t := by
        simpa using (intervalIntegral.integral_comp_add_left
          (f := hsum j (deriv g)) (a := 0) (b := 1) x)
      have e2 : ∫ t in x..(x + 1), hsum j (deriv g) t
          = ∫ t in x..(x + 1), deriv (hsum j g) t := by
        apply intervalIntegral.integral_congr
        intro t _
        rw [deriv_hsum hg.1]
      have e3 : ∫ t in x..(x + 1), deriv (hsum j g) t = hsum j g (x + 1) - hsum j g x := by
        apply intervalIntegral.integral_deriv_eq_sub
        · intro y _
          exact (hcd.differentiable (by simp)).differentiableAt
        · exact ((contDiff_infty_iff_deriv.mp hcd).2).continuous.intervalIntegrable _ _
      rw [e1, e2, e3]
    have hnn : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ hsum j (- deriv g) (x + t) := by
      intro t ht
      exact ih (- deriv g) (cm_neg_deriv hg) (x + t) (by linarith [ht.1, ht.2])
    have hInt : 0 ≤ ∫ t in (0 : ℝ)..1, hsum j (- deriv g) (x + t) :=
      intervalIntegral.integral_nonneg (by norm_num) hnn
    have heq : ∫ t in (0 : ℝ)..1, hsum j (- deriv g) (x + t)
        = - ∫ t in (0 : ℝ)..1, hsum j (deriv g) (x + t) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro t _
      show hsum j (- deriv g) (x + t) = - hsum j (deriv g) (x + t)
      exact hsum_neg j (deriv g) (x + t)
    rw [hsum_succ_sub]
    linarith [hftc, hInt, heq]

end Kyprianou.Ch09

theorem solution :
  ∀ f : ℝ → ℝ,
    StochasticOrders.LaplaceTransform.CompletelyMonotone f →
    ∀ j k : ℕ, 0 ≤ ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * f (k + 1 + i) := by
  intro f hf j k
  have h := Kyprianou.Ch09.hsum_nonneg j f hf ((k : ℝ) + 1) (by positivity)
  rw [Kyprianou.Ch09.hsum] at h
  have hsum_eq : (∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * f (k + 1 + i))
      = ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * f ((k : ℝ) + 1 + i) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 2
  rw [hsum_eq]
  exact h

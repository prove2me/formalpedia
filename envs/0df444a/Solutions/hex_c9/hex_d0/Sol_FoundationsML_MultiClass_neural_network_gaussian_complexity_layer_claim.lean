-- Prove2me | solution 1 for FoundationsML.MultiClass.neural_network_gaussian_complexity_layer_claim
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:02:17.659563+00:00
-- url     : https://prove2.me/submissions/29ae9c8f-5941-4aa8-a590-b21d6283c6e6

import Mathlib

open MeasureTheory ProbabilityTheory Real

namespace KPNNFAux

lemma gauss_abs_mean : ∫ x, |x| ∂(gaussianReal 0 1) = Real.sqrt (2 / π) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have hf : (fun x : ℝ => gaussianPDFReal 0 1 x • |x|) =
      fun x => (fun y : ℝ => (Real.sqrt (2 * π))⁻¹ * (y * Real.exp (-(1 / 2) * y ^ 2))) |x| := by
    funext x
    simp only [gaussianPDFReal_def, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero, sq_abs]
    ring_nf
  rw [hf, integral_comp_abs (f := fun y : ℝ => (Real.sqrt (2 * π))⁻¹ * (y * Real.exp (-(1 / 2) * y ^ 2))),
    integral_const_mul]
  have hI : ∫ y in Set.Ioi (0 : ℝ), y * Real.exp (-(1 / 2) * y ^ 2) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num)
    have e : ∫ y in Set.Ioi (0 : ℝ), y * Real.exp (-(1 / 2) * y ^ 2) =
        ∫ y in Set.Ioi (0 : ℝ), y ^ (1 : ℝ) * Real.exp (-(1 / 2) * y ^ (2 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
      simp only [Real.rpow_one]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e, h]
    norm_num
  rw [hI, mul_one]
  have hpi : 0 < π := Real.pi_pos
  rw [show (2 : ℝ) / π = 4 / (2 * π) by field_simp; ring, Real.sqrt_div' _ (by positivity),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  ring


lemma coord_integral0 :
    ∫ v : Fin 1 → ℝ, |v 0| ∂(Measure.pi fun _ : Fin 1 => gaussianReal 0 1) = Real.sqrt (2 / π) := by
  have hmp := measurePreserving_eval (μ := fun _ : Fin 1 => gaussianReal 0 1) 0
  rw [← gauss_abs_mean]
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable continuous_abs.aestronglyMeasurable]

end KPNNFAux

open KPNNFAux

theorem solution : ¬ (∀ {S : Type} (n : ℕ) (_ : 0 < n) (X : Fin n → S) (H : Set (S → ℝ))
    (_ : H.Nonempty) (_ : ∀ h ∈ H, ∀ x, |h x| ≤ 1) (σ : ℝ → ℝ) (L A : ℝ) (_ : 0 ≤ L)
    (_ : 0 ≤ A) (_ : ∀ u, |σ u| ≤ 1) (_ : ∀ u v, |σ u - σ v| ≤ L * |u - v|),
    ∫ g, sSup ((fun f : S → ℝ => |(1 / (n : ℝ)) * ∑ i, g i * f (X i)|) ''
        ({f : S → ℝ | ∃ (m : ℕ) (w : Fin m → ℝ) (hs : Fin m → S → ℝ),
          (∀ k, hs k ∈ H) ∧ ∑ k, |w k| ≤ A ∧ f = fun x => σ (∑ k, w k * hs k x)} ∪ H))
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ≤
      (2 * L * A + 1) * ∫ g, sSup ((fun f : S → ℝ => |(1 / (n : ℝ)) * ∑ i, g i * f (X i)|) '' H)
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) := by
  intro h
  have hH : ({0} : Set (Unit → ℝ)).Nonempty := Set.singleton_nonempty _
  have hHb : ∀ f ∈ ({0} : Set (Unit → ℝ)), ∀ x, |f x| ≤ 1 := by
    intro f hf x; rw [Set.mem_singleton_iff] at hf; subst hf; simp
  have key := h (S := Unit) 1 one_pos (fun _ => ()) {0} hH hHb (fun _ => 1 / 2) 0 1 le_rfl
    zero_le_one (fun u => by norm_num [abs_of_pos]) (fun u v => by simp)
  -- the neuron class is the single constant 1/2
  have hN : {f : Unit → ℝ | ∃ (m : ℕ) (w : Fin m → ℝ) (hs : Fin m → Unit → ℝ),
      (∀ k, hs k ∈ ({0} : Set (Unit → ℝ))) ∧ ∑ k, |w k| ≤ 1 ∧
        f = fun x => (fun _ : ℝ => (1 / 2 : ℝ)) (∑ k, w k * hs k x)} = {fun _ => 1 / 2} := by
    ext f; constructor
    · rintro ⟨m, w, hs, -, -, rfl⟩; rfl
    · intro hf; rw [Set.mem_singleton_iff] at hf; subst hf
      exact ⟨0, Fin.elim0, Fin.elim0, fun k => k.elim0, by simp, rfl⟩
  rw [hN] at key
  have hL : ∀ g : Fin 1 → ℝ, sSup ((fun f : Unit → ℝ => |(1 / ((1 : ℕ) : ℝ)) * ∑ i, g i * f ((fun _ => ()) i)|) ''
      ({fun _ => 1 / 2} ∪ {0})) = |g 0| / 2 := by
    intro g
    rw [Set.image_union, Set.image_singleton, Set.image_singleton]
    simp only [Fin.sum_univ_one, Nat.cast_one, div_one, one_mul, Pi.zero_apply, mul_zero, abs_zero]
    rw [Set.singleton_union, csSup_pair, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    rw [max_eq_left (by positivity)]; ring
  have hR : ∀ g : Fin 1 → ℝ, sSup ((fun f : Unit → ℝ => |(1 / ((1 : ℕ) : ℝ)) * ∑ i, g i * f ((fun _ => ()) i)|) ''
      ({0} : Set (Unit → ℝ))) = 0 := by
    intro g; rw [Set.image_singleton]; simp
  simp_rw [hL, hR] at key
  simp only [MeasureTheory.integral_zero, mul_zero] at key
  rw [integral_div, coord_integral0] at key
  have : 0 < Real.sqrt (2 / π) := Real.sqrt_pos.2 (by positivity)
  linarith

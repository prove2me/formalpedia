-- Prove2me | solution 1 for BreakingSample.PolicyEval.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T02:13:04.911726+00:00
-- url     : https://prove2.me/submissions/d0b281fc-5e51-45e5-b18e-9d037fe89743

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_f8.hex_69.Def_BreakingSample_Perturbed_Model

namespace BreakingSampleAux

open Matrix

variable {S : Type} [Fintype S] [DecidableEq S]

theorem cmpM (M : Matrix S S ℝ) (h0 : ∀ s y, 0 ≤ M s y) (h1 : ∀ s, ∑ y, M s y = 1) (γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (x : S → ℝ) (h : ∀ s, γ * (M *ᵥ x) s ≤ x s) : ∀ s, 0 ≤ x s := by
  intro s
  haveI : Nonempty S := ⟨s⟩
  obtain ⟨s₀, -, hmin⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  have h2 : x s₀ ≤ (M *ᵥ x) s₀ := by
    simp only [Matrix.mulVec, dotProduct]
    calc x s₀ = ∑ y, M s₀ y * x s₀ := by rw [← Finset.sum_mul, h1 s₀, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hmin y (Finset.mem_univ y)) (h0 s₀ y)
  have h3 : γ * x s₀ ≤ x s₀ := le_trans (mul_le_mul_of_nonneg_left h2 hγ₀) (h s₀)
  have h4 : 0 ≤ x s₀ := by
    by_contra hneg
    push_neg at hneg
    nlinarith
  exact le_trans h4 (hmin s (Finset.mem_univ s))

theorem Aapp (M : Matrix S S ℝ) (γ : ℝ) (x : S → ℝ) (s : S) :
    ((1 - γ • M) *ᵥ x) s = x s - γ * (M *ᵥ x) s := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]

theorem detU (M : Matrix S S ℝ) (h0 : ∀ s y, 0 ≤ M s y) (h1 : ∀ s, ∑ y, M s y = 1) (γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : IsUnit (1 - γ • M).det := by
  have hinj0 : ∀ x : S → ℝ, (1 - γ • M) *ᵥ x = 0 → x = 0 := by
    intro x hx
    have hp := cmpM M h0 h1 γ hγ₀ hγ₁ x (fun s => by
      have := congrFun hx s
      rw [Aapp, Pi.zero_apply] at this
      linarith)
    have hn := cmpM M h0 h1 γ hγ₀ hγ₁ (-x) (fun s => by
      have := congrFun hx s
      rw [Aapp, Pi.zero_apply] at this
      rw [Matrix.mulVec_neg, Pi.neg_apply, Pi.neg_apply]
      linarith)
    funext s
    have := hn s
    rw [Pi.neg_apply] at this
    rw [Pi.zero_apply]
    exact le_antisymm (by linarith) (hp s)
  have hinj : Function.Injective (1 - γ • M).mulVec := by
    intro x y hxy
    exact sub_eq_zero.mp (hinj0 (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self]))
  exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)

theorem l11c (M : Matrix S S ℝ) (h0 : ∀ s y, 0 ≤ M s y) (h1 : ∀ s, ∑ y, M s y = 1)
    (ρ : S → ℝ) (hρ : ∀ s, 0 ≤ ρ s) (γ : ℝ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    ‖(1 - γ • M)⁻¹ *ᵥ (fun s => Real.sqrt (∑ y, M s y * ((1 - γ • M)⁻¹ *ᵥ ρ) y ^ 2 -
        (∑ y, M s y * ((1 - γ • M)⁻¹ *ᵥ ρ) y) ^ 2))‖ ≤
      ‖(1 - γ • M)⁻¹ *ᵥ ρ‖ / (γ * Real.sqrt (1 - γ)) := by
  have hdet := detU M h0 h1 γ hγ₀.le hγ₁
  have AR : ∀ v : S → ℝ, (1 - γ • M) *ᵥ ((1 - γ • M)⁻¹ *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have RA : ∀ v : S → ℝ, (1 - γ • M)⁻¹ *ᵥ ((1 - γ • M) *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have Rpos : ∀ v : S → ℝ, (∀ s, 0 ≤ v s) → ∀ s, 0 ≤ ((1 - γ • M)⁻¹ *ᵥ v) s := fun v hv =>
    cmpM M h0 h1 γ hγ₀.le hγ₁ _ (fun s => by
      have := congrFun (AR v) s
      rw [Aapp] at this
      linarith [hv s])
  have Rmono : ∀ v w : S → ℝ, (∀ s, v s ≤ w s) →
      ∀ s, ((1 - γ • M)⁻¹ *ᵥ v) s ≤ ((1 - γ • M)⁻¹ *ᵥ w) s := fun v w hvw s => by
    have := Rpos (w - v) (fun s => by rw [Pi.sub_apply]; linarith [hvw s]) s
    rw [Matrix.mulVec_sub, Pi.sub_apply] at this
    linarith
  have hq : 0 < Real.sqrt (1 - γ) := Real.sqrt_pos.mpr (by linarith)
  have hq2 : 1 - γ = Real.sqrt (1 - γ) ^ 2 := (Real.sq_sqrt (by linarith)).symm
  generalize hV : (1 - γ • M)⁻¹ *ᵥ ρ = V
  have hVpos : ∀ s, 0 ≤ V s := fun s => by rw [← hV]; exact Rpos ρ hρ s
  have hB0 : 0 ≤ ‖V‖ := norm_nonneg V
  have hVB : ∀ s, V s ≤ ‖V‖ := fun s =>
    (le_abs_self _).trans ((Real.norm_eq_abs (V s)) ▸ norm_le_pi_norm V s)
  have hVeq : ∀ s, V s - γ * (M *ᵥ V) s = ρ s := fun s => by
    have := congrFun (AR ρ) s
    rwa [Aapp, hV] at this
  have hvar0 : ∀ s, 0 ≤ ∑ y, M s y * V y ^ 2 - (∑ y, M s y * V y) ^ 2 := by
    intro s
    have := (even_two.convexOn_pow (𝕜 := ℝ)).map_sum_le (t := Finset.univ) (w := fun y => M s y)
      (p := V) (fun y _ => h0 s y) (h1 s) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at this
    linarith
  have hR1 : (1 - γ • M)⁻¹ *ᵥ (fun _ : S => (1 : ℝ)) = fun _ => 1 / (1 - γ) := by
    have : (1 - γ • M) *ᵥ (fun _ : S => 1 / (1 - γ)) = fun _ => (1 : ℝ) := by
      funext s
      rw [Aapp]
      have : (M *ᵥ fun _ : S => 1 / (1 - γ)) s = 1 / (1 - γ) := by
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.sum_mul, h1 s, one_mul]
      rw [this]
      have : (1 : ℝ) - γ ≠ 0 := by linarith
      field_simp
    rw [← this, RA]
  have hRvar : ∀ s, ((1 - γ • M)⁻¹ *ᵥ
      (fun s => ∑ y, M s y * V y ^ 2 - (∑ y, M s y * V y) ^ 2)) s ≤ ‖V‖ ^ 2 / γ ^ 2 := by
    intro s
    have hU : ∀ s, ∑ y, M s y * V y ^ 2 - (∑ y, M s y * V y) ^ 2 ≤
        (((1 / γ ^ 2) • ((2 * ‖V‖) • ρ - (1 - γ • M) *ᵥ (fun y => V y ^ 2)) : S → ℝ)) s := by
      intro s
      rw [Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, Aapp, smul_eq_mul, smul_eq_mul]
      have e := hVeq s
      simp only [Matrix.mulVec, dotProduct] at e ⊢
      have hm2 : 0 ≤ ∑ y, M s y * V y ^ 2 :=
        Finset.sum_nonneg fun y _ => mul_nonneg (h0 s y) (sq_nonneg _)
      set m1 := ∑ y, M s y * V y
      set m2 := ∑ y, M s y * V y ^ 2
      have e1 : γ ^ 2 * m1 ^ 2 = (V s - ρ s) ^ 2 := by
        have : γ * m1 = V s - ρ s := by linarith
        rw [← this]; ring
      have e2 : γ ^ 2 * m2 ≤ γ * m2 := by
        nlinarith [mul_nonneg (mul_nonneg hγ₀.le (by linarith : (0 : ℝ) ≤ 1 - γ)) hm2]
      have e3 : 2 * V s * ρ s ≤ 2 * ‖V‖ * ρ s := by nlinarith [hVB s, hρ s]
      have e4 : 0 ≤ ρ s ^ 2 := sq_nonneg _
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      nlinarith
    have h := Rmono _ _ hU s
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, RA, hV, Pi.smul_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h
    have : 1 / γ ^ 2 * (2 * ‖V‖ * V s - V s ^ 2) ≤ ‖V‖ ^ 2 / γ ^ 2 := by
      rw [one_div, inv_mul_eq_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [sq_nonneg (‖V‖ - V s)]
    linarith
  have hc : ∀ c : ℝ, 0 < c → ∀ s, ((1 - γ • M)⁻¹ *ᵥ
      (fun s => Real.sqrt (∑ y, M s y * V y ^ 2 - (∑ y, M s y * V y) ^ 2))) s ≤
      ‖V‖ ^ 2 / (2 * c * γ ^ 2) + c / (2 * (1 - γ)) := by
    intro c hc s
    have hamgm : ∀ s, Real.sqrt (∑ y, M s y * V y ^ 2 - (∑ y, M s y * V y) ^ 2) ≤
        (((1 / (2 * c)) • (fun s => ∑ y, M s y * V y ^ 2 - (∑ y, M s y * V y) ^ 2) +
          (c / 2) • (fun _ : S => (1 : ℝ)) : S → ℝ)) s := by
      intro s
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_one]
      have hx := Real.sq_sqrt (hvar0 s)
      obtain ⟨x, hxd⟩ : ∃ x, x = Real.sqrt (∑ y, M s y * V y ^ 2 - (∑ y, M s y * V y) ^ 2) :=
        ⟨_, rfl⟩
      rw [← hxd] at hx ⊢
      have h2 : 0 ≤ (x - c) ^ 2 / (2 * c) := by positivity
      have e : (x - c) ^ 2 / (2 * c) = 1 / (2 * c) * x ^ 2 + c / 2 - x := by
        field_simp
        ring
      rw [hx] at e
      linarith
    have h := Rmono _ _ hamgm s
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hR1, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h
    have h3 : 1 / (2 * c) * ((1 - γ • M)⁻¹ *ᵥ
        (fun s => ∑ y, M s y * V y ^ 2 - (∑ y, M s y * V y) ^ 2)) s ≤
        ‖V‖ ^ 2 / (2 * c * γ ^ 2) := by
      calc _ ≤ 1 / (2 * c) * (‖V‖ ^ 2 / γ ^ 2) :=
            mul_le_mul_of_nonneg_left (hRvar s) (by positivity)
        _ = _ := by field_simp
    have h4 : c / 2 * (1 / (1 - γ)) = c / (2 * (1 - γ)) := by
      have : (1 : ℝ) - γ ≠ 0 := by linarith
      field_simp
    linarith
  have hpos : 0 ≤ ‖V‖ / (γ * Real.sqrt (1 - γ)) := by positivity
  rw [pi_norm_le_iff_of_nonneg hpos]
  intro s
  rw [Real.norm_eq_abs, abs_of_nonneg (Rpos _ (fun _ => Real.sqrt_nonneg _) s)]
  rcases hB0.eq_or_lt with hB | hB
  · rw [← hB, zero_div]
    by_contra hcon
    push_neg at hcon
    have := hc ((1 - γ) * ((1 - γ • M)⁻¹ *ᵥ
      (fun s => Real.sqrt (∑ y, M s y * V y ^ 2 - (∑ y, M s y * V y) ^ 2))) s)
      (mul_pos (by linarith) hcon) s
    rw [← hB] at this
    have h5 : (1 - γ) * ((1 - γ • M)⁻¹ *ᵥ
        (fun s => Real.sqrt (∑ y, M s y * V y ^ 2 - (∑ y, M s y * V y) ^ 2))) s /
        (2 * (1 - γ)) = ((1 - γ • M)⁻¹ *ᵥ
        (fun s => Real.sqrt (∑ y, M s y * V y ^ 2 - (∑ y, M s y * V y) ^ 2))) s / 2 := by
      have : (1 : ℝ) - γ ≠ 0 := by linarith
      field_simp
    rw [h5] at this
    simp at this
    linarith
  · have := hc (‖V‖ * Real.sqrt (1 - γ) / γ) (by positivity) s
    have e : ‖V‖ ^ 2 / (2 * (‖V‖ * Real.sqrt (1 - γ) / γ) * γ ^ 2) +
        ‖V‖ * Real.sqrt (1 - γ) / γ / (2 * (1 - γ)) = ‖V‖ / (γ * Real.sqrt (1 - γ)) := by
      rw [hq2, Real.sqrt_sq hq.le]
      field_simp
      ring
    rw [e] at this
    exact this

theorem res_unique (M : Matrix S S ℝ) (h0 : ∀ s y, 0 ≤ M s y) (h1 : ∀ s, ∑ y, M s y = 1) (γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (V ρ : S → ℝ) (h : ∀ s, V s - γ * (M *ᵥ V) s = ρ s) :
    (1 - γ • M)⁻¹ *ᵥ ρ = V := by
  have hdet := detU M h0 h1 γ hγ₀ hγ₁
  have : (1 - γ • M) *ᵥ V = ρ := funext fun s => by rw [Aapp]; exact h s
  rw [← this, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

theorem res_bound (M : Matrix S S ℝ) (h0 : ∀ s y, 0 ≤ M s y) (h1 : ∀ s, ∑ y, M s y = 1) (γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : S → ℝ) (c : ℝ) (hρ0 : ∀ s, 0 ≤ ρ s) (hρc : ∀ s, ρ s ≤ c) :
    ∀ s, 0 ≤ ((1 - γ • M)⁻¹ *ᵥ ρ) s ∧ ((1 - γ • M)⁻¹ *ᵥ ρ) s ≤ c / (1 - γ) := by
  have hdet := detU M h0 h1 γ hγ₀ hγ₁
  have AR : (1 - γ • M) *ᵥ ((1 - γ • M)⁻¹ *ᵥ ρ) = ρ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hne : (1 : ℝ) - γ ≠ 0 := by linarith
  have hp := cmpM M h0 h1 γ hγ₀ hγ₁ ((1 - γ • M)⁻¹ *ᵥ ρ) (fun s => by
    have := congrFun AR s
    rw [Aapp] at this
    linarith [hρ0 s])
  have hu := cmpM M h0 h1 γ hγ₀ hγ₁ (fun s => c / (1 - γ) - ((1 - γ • M)⁻¹ *ᵥ ρ) s) (fun s => by
    have := congrFun AR s
    rw [Aapp] at this
    have e : (M *ᵥ fun s => c / (1 - γ) - ((1 - γ • M)⁻¹ *ᵥ ρ) s) s =
        c / (1 - γ) - (M *ᵥ ((1 - γ • M)⁻¹ *ᵥ ρ)) s := by
      simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, h1 s, one_mul]
    rw [e]
    have e2 : c / (1 - γ) - γ * (c / (1 - γ)) = c := by field_simp
    linarith [hρc s])
  exact fun s => ⟨hp s, by linarith [hu s]⟩

end BreakingSampleAux

open FoundationsML.ReinforcementLearning Matrix in
theorem solution {S A : Type} [Fintype S] [DecidableEq S] (P : S → A → S → ℝ)
    (hP : IsTransitionKernel P) (π : S → A) (ρ : S → ℝ) (hρ : ∀ s, 0 ≤ ρ s) (γ : ℝ)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    ‖BreakingSample.Perturbed.resolvent P γ π *ᵥ
        (fun s => Real.sqrt (BreakingSample.Perturbed.varPi P π
          (BreakingSample.Perturbed.resolvent P γ π *ᵥ ρ) s))‖ ≤
      4 / (γ * Real.sqrt (1 - γ)) * ‖BreakingSample.Perturbed.resolvent P γ π *ᵥ ρ‖ := by
  unfold BreakingSample.Perturbed.resolvent
  have h := BreakingSampleAux.l11c (BreakingSample.Perturbed.policyMatrix P π)
    (fun s y => (hP s (π s)).1 y) (fun s => (hP s (π s)).2) ρ hρ γ hγ₀ hγ₁
  refine le_trans h ?_
  have hq : 0 < Real.sqrt (1 - γ) := Real.sqrt_pos.mpr (by linarith)
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have := norm_nonneg ((1 - γ • BreakingSample.Perturbed.policyMatrix P π)⁻¹ *ᵥ ρ)
  linarith

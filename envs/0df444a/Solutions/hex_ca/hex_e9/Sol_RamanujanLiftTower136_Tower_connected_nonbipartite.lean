-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.connected_nonbipartite
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:58:53.484779+00:00
-- url     : https://prove2.me/submissions/d43e5f1a-b38c-40e5-aa74-bea4a5dc8c84

import Mathlib

namespace RLT136CN

variable {V : Type} [Fintype V] {d : ℕ}

theorem adj_symm (f : Fin d → Equiv.Perm V) (r : Fin d → Fin d) (hr : Function.Involutive r)
    (hf : ∀ j, f (r j) = (f j)⁻¹) (g h : V → ℝ) :
    ∑ t, g t * ∑ j, h (f j t) = ∑ t, h t * ∑ j, g (f j t) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun t j => h t * g (f j t))]
  calc ∑ j, ∑ t, g t * h (f j t) = ∑ j, ∑ s, h s * g (f (r j) s) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hf j, ← Equiv.sum_comp (f j) (fun s => h s * g ((f j)⁻¹ s))]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp [mul_comm]
    _ = ∑ j, ∑ s, h s * g (f j s) :=
        Equiv.sum_comp (hr.toPerm r) (fun j => ∑ s, h s * g (f j s))

/-- Paragraph after Prop 5.1: a Rayleigh bound `σ < d` on mean-zero functions forces the
eigenvalue `d` to have only constant eigenvectors (connectedness) and excludes `-d`
(non-bipartiteness). -/
theorem connected_nonbipartite (f : Fin d → Equiv.Perm V) (r : Fin d → Fin d)
    (hr : Function.Involutive r) (hf : ∀ j, f (r j) = (f j)⁻¹) (σ : ℝ) (hσ : 0 ≤ σ)
    (hd : σ < d)
    (hR : ∀ w : V → ℝ, ∑ t, w t = 0 → |∑ t, w t * ∑ j, w (f j t)| ≤ σ * ∑ t, w t ^ 2) :
    (∀ h : V → ℝ, (∀ t, ∑ j, h (f j t) = d * h t) → ∀ s t, h s = h t) ∧
    (∀ h : V → ℝ, (∀ t, ∑ j, h (f j t) = -(d * h t)) → h = 0) := by
  have hdpos : (0 : ℝ) < d := lt_of_le_of_lt hσ hd
  -- mean-zero decomposition
  have key : ∀ h : V → ℝ, ∀ c : ℝ, ∑ t, (h t - c) = 0 →
      ∑ t, ∑ j, (h (f j t) - c) = 0 := by
    intro h c hc
    have := adj_symm f r hr hf (fun _ => (1 : ℝ)) (fun t => h t - c)
    simp only [one_mul] at this
    rw [this]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [← Finset.sum_mul, hc, zero_mul]
  have wzero : ∀ w : V → ℝ, ∑ t, w t = 0 → |∑ t, w t * ∑ j, w (f j t)| = d * ∑ t, w t ^ 2 →
      w = 0 := by
    intro w hw heq
    have h1 := hR w hw
    have hnn : 0 ≤ ∑ t, w t ^ 2 := Finset.sum_nonneg fun t _ => sq_nonneg _
    have h0 : ∑ t, w t ^ 2 = 0 := by nlinarith
    funext t
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => sq_nonneg (w t))).mp h0 t (Finset.mem_univ _)
    simpa using this
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨fun h _ s => isEmptyElim s, fun h _ => funext fun t => isEmptyElim t⟩
  have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  refine ⟨fun h hh => ?_, fun h hh => ?_⟩
  · set c := (∑ t, h t) / Fintype.card V
    set w : V → ℝ := fun t => h t - c
    have hw : ∑ t, w t = 0 := by
      simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
      field_simp; ring
    have hAw : ∀ t, ∑ j, w (f j t) = d * w t := by
      intro t
      simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hh t]
      ring
    have hw0 : w = 0 := by
      apply wzero w hw
      simp only [hAw]
      rw [show ∑ t, w t * (d * w t) = d * ∑ t, w t ^ 2 by rw [Finset.mul_sum]; congr 1; ext; ring]
      rw [abs_of_nonneg (mul_nonneg hdpos.le (Finset.sum_nonneg fun t _ => sq_nonneg _))]
    intro s t
    have hs := congrFun hw0 s
    have ht := congrFun hw0 t
    simp only [w, Pi.zero_apply] at hs ht
    linarith
  · set c := (∑ t, h t) / Fintype.card V
    set w : V → ℝ := fun t => h t - c
    have hw : ∑ t, w t = 0 := by
      simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
      field_simp; ring
    have hAw : ∀ t, ∑ j, w (f j t) = -(d * w t) - 2 * d * c := by
      intro t
      simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hh t]
      ring
    have hc0 : c = 0 := by
      have h1 := key h c hw
      simp only [Finset.sum_sub_distrib] at h1
      have h2 : ∑ t, ∑ j, w (f j t) = 0 := by simpa [w, Finset.sum_sub_distrib] using h1
      simp only [hAw, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, hw,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
      have : 2 * d * c * Fintype.card V = 0 := by linarith
      rcases mul_eq_zero.mp this with h3 | h3
      · rcases mul_eq_zero.mp h3 with h4 | h4
        · nlinarith
        · exact h4
      · linarith
    have hAw' : ∀ t, ∑ j, w (f j t) = -(d * w t) := by intro t; rw [hAw, hc0]; ring
    have hw0 : w = 0 := by
      apply wzero w hw
      simp only [hAw']
      rw [show ∑ t, w t * -(d * w t) = -(d * ∑ t, w t ^ 2) by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; congr 1; ext; ring]
      rw [abs_neg, abs_of_nonneg (mul_nonneg hdpos.le (Finset.sum_nonneg fun t _ => sq_nonneg _))]
    funext t
    have := congrFun hw0 t
    simp only [w, Pi.zero_apply, hc0, sub_zero] at this
    simpa using this

end RLT136CN

theorem solution :
    ∀ {V : Type} [Fintype V] {d : ℕ} (f : Fin d → Equiv.Perm V) (r : Fin d → Fin d),
      Function.Involutive r → (∀ j, f (r j) = (f j)⁻¹) → ∀ σ : ℝ, 0 ≤ σ → σ < d →
      (∀ w : V → ℝ, ∑ t, w t = 0 → |∑ t, w t * ∑ j, w (f j t)| ≤ σ * ∑ t, w t ^ 2) →
      (∀ h : V → ℝ, (∀ t, ∑ j, h (f j t) = d * h t) → ∀ s t, h s = h t) ∧
      (∀ h : V → ℝ, (∀ t, ∑ j, h (f j t) = -(d * h t)) → h = 0) := by
  intro V _ d f r hr hf σ hσ hd hR
  exact RLT136CN.connected_nonbipartite f r hr hf σ hσ hd hR

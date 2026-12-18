-- Prove2me | solution 1 for CarbonPricingTraffic.proposition_4_2_potential
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:53:17.479418+00:00
-- url     : https://prove2.me/submissions/2283f964-b3e9-488f-9bf4-cd04ae9dceee

import Mathlib

theorem solution {P : Type} [Fintype P] (g : (P → ℝ) → (P → ℝ))
    (Jg : (P → ℝ) → ((P → ℝ) →L[ℝ] (P → ℝ))) (κ : ℝ) (hκ : 0 ≤ κ)
    (hJ : ∀ x, HasFDerivAt g (Jg x) x)
    (hsym : ∀ x u v, Jg x u ⬝ᵥ v = Jg x v ⬝ᵥ u)
    (hhom : ∀ α : ℝ, 0 < α → ∀ x, g (α • x) = α ^ κ • g x) :
    (∀ x, Jg x x = κ • g x) ∧
    ∀ x v, HasDerivAt (fun t : ℝ => 1 / (κ + 1) * (g (x + t • v) ⬝ᵥ (x + t • v))) (g x ⬝ᵥ v) 0 := by
  have euler : ∀ x, Jg x x = κ • g x := by
    intro x
    have hs : HasDerivAt (fun t : ℝ => t • x) x 1 := by
      simpa using (hasDerivAt_id (1:ℝ)).smul_const x
    have h1 : HasDerivAt (fun t : ℝ => g (t • x)) (Jg x x) 1 := by
      have hD1 : HasFDerivAt g (Jg x) ((fun t : ℝ => t • x) 1) := by simpa using hJ x
      have := hD1.comp_hasDerivAt 1 hs
      simpa [Function.comp_def] using this
    have h2 : HasDerivAt (fun t : ℝ => t ^ κ • g x) (κ • g x) 1 := by
      have := (Real.hasDerivAt_rpow_const (x := 1) (p := κ) (Or.inl one_ne_zero)).smul_const (g x)
      simpa using this
    have heq : (fun t : ℝ => g (t • x)) =ᶠ[nhds 1] fun t => t ^ κ • g x := by
      filter_upwards [lt_mem_nhds one_pos] with t ht using hhom t ht x
    exact h1.unique (h2.congr_of_eventuallyEq heq)
  refine ⟨euler, ?_⟩
  intro x v
  have hγ : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hgγ : HasDerivAt (fun t : ℝ => g (x + t • v)) (Jg x v) 0 := by
    have hD0 : HasFDerivAt g (Jg x) ((fun t : ℝ => x + t • v) 0) := by simpa using hJ x
    have := hD0.comp_hasDerivAt 0 hγ
    simpa [Function.comp_def] using this
  have hcomp : ∀ p, HasDerivAt (fun t : ℝ => g (x + t • v) p * (x + t • v) p)
      (Jg x v p * x p + g x p * v p) 0 := by
    intro p
    have h1 : HasDerivAt (fun t : ℝ => g (x + t • v) p) (Jg x v p) 0 :=
      (hasDerivAt_pi.mp hgγ) p
    have h2 : HasDerivAt (fun t : ℝ => (x + t • v) p) (v p) 0 :=
      (hasDerivAt_pi.mp hγ) p
    have := h1.fun_mul h2
    simpa using this
  have hsum : HasDerivAt (fun t : ℝ => g (x + t • v) ⬝ᵥ (x + t • v))
      (∑ p, (Jg x v p * x p + g x p * v p)) 0 := by
    have := HasDerivAt.fun_sum (u := Finset.univ) (fun p _ => hcomp p)
    simpa [dotProduct] using this
  have hval : ∑ p, (Jg x v p * x p + g x p * v p) = (κ + 1) * (g x ⬝ᵥ v) := by
    rw [Finset.sum_add_distrib]
    have e1 : ∑ p, Jg x v p * x p = Jg x v ⬝ᵥ x := rfl
    have e2 : ∑ p, g x p * v p = g x ⬝ᵥ v := rfl
    rw [e1, e2, hsym, euler, smul_dotProduct, smul_eq_mul]
    ring
  rw [hval] at hsum
  have hk : κ + 1 ≠ 0 := by linarith
  have := hsum.const_mul (1 / (κ + 1))
  rw [← mul_assoc, one_div_mul_cancel hk, one_mul] at this
  exact this

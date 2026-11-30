-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_20_factor_uniqueness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:54:06.776142+00:00
-- url     : https://prove2.me/submissions/86fbecac-a2a3-4bbd-a3fc-7bec370bc9a0

import Mathlib

set_option autoImplicit false

theorem solution {n d : ℕ} (L R : Fin d → Fin n) (hinj : Function.Injective (Sum.elim L R))
    (B B' : Fin d → Bool → Bool → ℂ) (c : ℂ)
    (hprop : ∀ x : Fin n → Bool,
      ∏ k, B k (x (L k)) (x (R k)) = c * ∏ k, B' k (x (L k)) (x (R k)))
    (hnz : ∃ x₀ : Fin n → Bool, ∏ k, B k (x₀ (L k)) (x₀ (R k)) ≠ 0) :
    ∀ k, ∃ μ : ℂ, μ ≠ 0 ∧ ∀ p q : Bool, B k p q = μ * B' k p q := by
  have hLL : ∀ k k', L k = L k' → k = k' := fun k k' h =>
    Sum.inl.inj (hinj (by simpa using h))
  have hRR : ∀ k k', R k = R k' → k = k' := fun k k' h =>
    Sum.inr.inj (hinj (by simpa using h))
  have hLR : ∀ k k', L k ≠ R k' := fun k k' h => by
    have := hinj (a₁ := Sum.inl k) (a₂ := Sum.inr k') (by simpa using h)
    cases this
  obtain ⟨x₀, hx₀⟩ := hnz
  intro k
  -- overwrite the pair `k` of `x₀`
  set y : Bool → Bool → Fin n → Bool := fun p q =>
    Function.update (Function.update x₀ (L k) p) (R k) q with hy
  have yL : ∀ p q, y p q (L k) = p := by
    intro p q; simp only [hy]; rw [Function.update_of_ne (hLR k k), Function.update_self]
  have yR : ∀ p q, y p q (R k) = q := by
    intro p q; simp only [hy]; rw [Function.update_self]
  have yLo : ∀ p q k', k' ≠ k → y p q (L k') = x₀ (L k') := by
    intro p q k' h; simp only [hy]
    rw [Function.update_of_ne (hLR k' k), Function.update_of_ne (fun e => h (hLL _ _ e))]
  have yRo : ∀ p q k', k' ≠ k → y p q (R k') = x₀ (R k') := by
    intro p q k' h; simp only [hy]
    rw [Function.update_of_ne (fun e => h (hRR _ _ e)), Function.update_of_ne (fun e => hLR k k' e.symm)]
  -- the products at `y p q` split off the factor `k`
  set P : ℂ := ∏ k' ∈ Finset.univ.erase k, B k' (x₀ (L k')) (x₀ (R k')) with hP
  set P' : ℂ := ∏ k' ∈ Finset.univ.erase k, B' k' (x₀ (L k')) (x₀ (R k')) with hP'
  have split : ∀ (C : Fin d → Bool → Bool → ℂ) (p q : Bool),
      ∏ k', C k' (y p q (L k')) (y p q (R k')) =
        C k p q * ∏ k' ∈ Finset.univ.erase k, C k' (x₀ (L k')) (x₀ (R k')) := by
    intro C p q
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), yL, yR]
    congr 1
    refine Finset.prod_congr rfl (fun k' hk' => ?_)
    have h := (Finset.mem_erase.mp hk').1
    rw [yLo p q k' h, yRo p q k' h]
  have hx₀' : y (x₀ (L k)) (x₀ (R k)) = x₀ := by
    simp only [hy]; rw [Function.update_eq_self, Function.update_eq_self]
  have h0 := hprop x₀
  rw [← hx₀', split B, split B'] at h0
  rw [← hx₀', split B] at hx₀
  have hPne : P ≠ 0 := right_ne_zero_of_mul hx₀
  have hcP' : c * P' ≠ 0 := by
    intro h
    apply hx₀
    rw [h0]
    calc c * (B' k (x₀ (L k)) (x₀ (R k)) * P') = B' k (x₀ (L k)) (x₀ (R k)) * (c * P') := by ring
      _ = 0 := by rw [h, mul_zero]
  refine ⟨c * P' / P, div_ne_zero hcP' hPne, fun p q => ?_⟩
  have hpq := hprop (y p q)
  rw [split B, split B'] at hpq
  field_simp
  linear_combination hpq

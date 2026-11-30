-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_18_endpoint_one_pair
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:15:46.632136+00:00
-- url     : https://prove2.me/submissions/6a36b6d0-caf3-45e0-b39f-674e200ee96f

import Mathlib

set_option autoImplicit false

theorem solution (N : ℕ) (hN : Odd N) (p t lam : ℂ) (hp : p ≠ 0) (hlam : lam ^ N = 1)
    (x01 x02 x03 x12 x13 x23 : ℂ)
    (hB1 : (x01 = 0 ∧ x23 = 0) ∨
      ∃ α : ℂ, α ^ N = 1 ∧ x01 = -p * lam * α⁻¹ ∧ x23 = -p * α)
    (hB2 : (x02 = 0 ∧ x13 = 0) ∨
      ∃ α : ℂ, α ^ N = 1 ∧ x02 = -p * lam * α⁻¹ ∧ x13 = -p * α)
    (hB3 : (x03 = 0 ∧ x12 = 0) ∨
      ∃ α : ℂ, α ^ N = 1 ∧ x03 = -p * lam * α⁻¹ ∧ x12 = -p * α)
    (hR12 : ∃ α : ℂ, α ^ N = 1 ∧ ((x13 = -α * x01 ∧ x23 = -α * x02) ∨
      (x02 = 0 ∧ x13 = 0 ∧ x23 = α * x01) ∨ (x01 = 0 ∧ x23 = 0 ∧ x13 = α * x02)))
    (hR13 : ∃ α : ℂ, α ^ N = 1 ∧ ((x12 = -α * x01 ∧ x23 = -α * x03) ∨
      (x03 = 0 ∧ x12 = 0 ∧ x23 = α * x01) ∨ (x01 = 0 ∧ x23 = 0 ∧ x12 = α * x03)))
    (hR23 : ∃ α : ℂ, α ^ N = 1 ∧ ((x12 = -α * x02 ∧ x13 = -α * x03) ∨
      (x03 = 0 ∧ x12 = 0 ∧ x13 = α * x02) ∨ (x02 = 0 ∧ x13 = 0 ∧ x12 = α * x03))) :
    ¬ (x01 ≠ 0 ∧ x02 ≠ 0) ∧ ¬ (x01 ≠ 0 ∧ x03 ≠ 0) ∧ ¬ (x02 ≠ 0 ∧ x03 ≠ 0) := by
  -- the core obstruction: a proportional relation with ratio in -μ_N between two
  -- coefficients that both lie in -p μ_N
  have core : ∀ a b c d : ℂ, a ≠ 0 → b ≠ 0 → (-a / p) ^ N = 1 → (-c / p) ^ N = 1 →
      (∃ α : ℂ, α ^ N = 1 ∧ ((c = -α * a ∧ d = -α * b) ∨ (b = 0 ∧ c = 0 ∧ d = α * a) ∨
        (a = 0 ∧ d = 0 ∧ c = α * b))) → False := by
    intro a b c d ha hb hpa hpc ⟨α, hα, h⟩
    rcases h with ⟨hc, -⟩ | ⟨hb0, -⟩ | ⟨ha0, -⟩
    · have e : -c / p = -α * (-a / p) := by rw [hc]; ring
      rw [e, mul_pow, hpa, neg_pow, hα, hN.neg_one_pow] at hpc
      norm_num at hpc
    · exact hb hb0
    · exact ha ha0
  -- entries of a nonzero pair lie in -p μ_N
  have mem : ∀ u v : ℂ, ((u = 0 ∧ v = 0) ∨ ∃ α : ℂ, α ^ N = 1 ∧ u = -p * lam * α⁻¹ ∧ v = -p * α) →
      u ≠ 0 → v ≠ 0 ∧ (-u / p) ^ N = 1 ∧ (-v / p) ^ N = 1 := by
    intro u v h hu
    rcases h with ⟨hu0, -⟩ | ⟨α, hα, rfl, rfl⟩
    · exact absurd hu0 hu
    · have hα0 : α ≠ 0 := by
        intro h0; rw [h0, zero_pow hN.pos.ne'] at hα; exact zero_ne_one hα
      refine ⟨by simp [hp, hα0], ?_, ?_⟩
      · have e : -(-p * lam * α⁻¹) / p = lam * α⁻¹ := by rw [div_eq_iff hp]; ring
        rw [e, mul_pow, inv_pow, hlam, hα, inv_one, one_mul]
      · have e : -(-p * α) / p = α := by rw [div_eq_iff hp]; ring
        rw [e, hα]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨_, ha, _⟩ := mem _ _ hB1 h1
    obtain ⟨h13, _, hc⟩ := mem _ _ hB2 h2
    exact core x01 x02 x13 x23 h1 h2 ha hc hR12
  · rintro ⟨h1, h3⟩
    obtain ⟨_, ha, _⟩ := mem _ _ hB1 h1
    obtain ⟨_, _, hc⟩ := mem _ _ hB3 h3
    exact core x01 x03 x12 x23 h1 h3 ha hc hR13
  · rintro ⟨h2, h3⟩
    obtain ⟨_, ha, _⟩ := mem _ _ hB2 h2
    obtain ⟨_, _, hc⟩ := mem _ _ hB3 h3
    exact core x02 x03 x12 x13 h2 h3 ha hc hR23

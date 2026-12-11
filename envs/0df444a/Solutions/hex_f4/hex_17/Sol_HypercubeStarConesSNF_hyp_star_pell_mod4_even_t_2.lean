-- Prove2me | solution 2 for HypercubeStarConesSNF.hyp_star_pell_mod4_even_t
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:24:29.533116+00:00
-- url     : https://prove2.me/submissions/063fc8b7-1234-4217-b724-93023c10d7c0

theorem solution (q : Nat) :
    (2 * (4 * q + 2) + 2) % 4 = 2 ∧ (4 * q + 2) % 4 = 2 := by
  have h1 : 2 * (4 * q + 2) + 2 = 2 + 4 * (2 * q + 1) := by omega
  have h2 : 4 * q + 2 = 2 + 4 * q := by omega
  rw [h1, h2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
  exact ⟨rfl, rfl⟩

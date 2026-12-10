-- Prove2me | solution 1 for YM187.su3_irrep_ibp_eigenvalues_and_prefactors
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:28:16.169084+00:00
-- url     : https://prove2.me/submissions/7fb898ca-cfec-439a-bd62-1fce916f3d81

theorem solution :
    (3 * 3 - 1 = 8) ∧
    (8 * 1 = 8) ∧
    (6 * 3 = 18) ∧
    (20 * 1 = 20) ∧
    -- Exact 2-step IBP denominators:
    -- (3/8)*(1/6) = 1/16; (1/16)*(1/6) = 1/96; (1/16)*(3/20) = 3/320; (3/8)*(1/3) = 1/8
    (3 * 1 * 16 = 8 * 6) ∧
    (16 * 6 = 96) ∧
    (16 * 20 = 320) ∧
    (3 * 1 * 8 = 8 * 3) ∧
    -- Exact Haar trace coefficient: (3/8) * (4/9) = 1/6, and (3/8)*(2/3) = 1/4 = Poincare
    (3 * 4 * 6 = 8 * 9) ∧
    (3 * 2 * 4 = 8 * 3) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm31_hierarchy_inversion_N2_vs_Nge3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:43:17.579783+00:00
-- url     : https://prove2.me/submissions/1b84b139-2c05-4258-892d-12d46aa92b3f

theorem solution (N : Int) (hN : N >= 3) :
    (422 * 2 < (1000 : Int)) /\ (1 * 3 < (2 * 2 : Int)) /\ (2 * 7 < (3 * 5 : Int)) /\
    (-(N - 2) <= -1) := by
  refine ⟨by decide, by decide, by decide, by omega⟩

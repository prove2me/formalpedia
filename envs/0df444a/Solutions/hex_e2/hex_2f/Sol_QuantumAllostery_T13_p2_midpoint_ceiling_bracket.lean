-- Prove2me | solution 1 for QuantumAllostery.T13_p2_midpoint_ceiling_bracket
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:14:34.146106+00:00
-- url     : https://prove2.me/submissions/e0f50fc3-10c7-4336-ae09-b460469a3014


theorem solution :
    (17320 * 17320 : Int) < 3 * 10000 * 10000 ∧
    (3 * 10000 * 10000 : Int) < (17321 * 17321 : Int) := by
  first
    | decide
    | omega
    | (intros; decide)
    | (intros; omega)
    | grind
    | (intros; simp only []; decide)
    | (simp only []; decide +kernel)
    | decide +kernel
    | (intros; grind)
    | (unfold c4Num c4Den; grind)
    | (unfold c4Den; decide)
    | (simp only [c4Num, c4Den]; decide)
    | (simp only [f55Num, f55Den]; decide)
    | (unfold c4Den; omega)
    | (subst_vars; grind)

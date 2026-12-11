-- Prove2me | solution 1 for QuantumEpigenetics.T22_hopf_determinant_positive
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:04:06.488407+00:00
-- url     : https://prove2.me/submissions/4d5f2c3b-a009-4d4f-a4f4-786134a618f0


theorem solution (g w : Int) (hosc : g * g < 4 * (w * w)) :
    0 < 4 * (w * w) - g * g := by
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

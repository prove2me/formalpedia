-- Prove2me | solution 1 for QuantumAllostery.T31_N1_conformer_denominator_expansion
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:13:48.245373+00:00
-- url     : https://prove2.me/submissions/7a19f2c5-99b3-4e94-b169-20c116860cd2


theorem solution (x R al : Int) :
    (1 + R + x) * (1 + al * x) =
    al * (x * x) + (1 + al * (1 + R)) * x + (1 + R) := by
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

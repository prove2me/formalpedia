-- Prove2me | solution 1 for QuantumAllostery.T36_strict_allosteric_hierarchy
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:13:45.990394+00:00
-- url     : https://prove2.me/submissions/4b6879eb-5bae-4967-bed6-de7e7e19b21c


theorem solution :
    -- 4 - 2*sqrt(2) < 3 - sqrt(3)  (from 32 < 36)
    -- 3 - sqrt(3) < 4/3 <=> 5/3 < sqrt(3) <=> 25 < 27!
    (32 : Int) < 36 ∧ (25 : Int) < 27 ∧ (4 : Int) < 6 := by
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

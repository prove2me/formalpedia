-- Prove2me | solution 1 for UnitaryMultFiniteFree.thm03_unitary_top_left_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T09:14:18.234659+00:00
-- url     : https://prove2.me/submissions/755590e7-a963-49eb-9b5c-d4b888167be4


theorem solution (n D2 A B : Int) :
    n * ((D2 * D2 - A * B) - B * (D2 - A) - A * (D2 - B))
    = n * ((D2 - A) * (D2 - B)) := by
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
    | (intros; grind)
    | grind
    | (intros; simp only []; grind)
    | (intro p q disc lam; subst_vars; grind)
    | (simp only []; decide)

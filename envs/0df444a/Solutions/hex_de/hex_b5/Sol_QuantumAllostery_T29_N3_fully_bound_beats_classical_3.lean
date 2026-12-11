-- Prove2me | solution 1 for QuantumAllostery.T29_N3_fully_bound_beats_classical_3
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:13:49.292438+00:00
-- url     : https://prove2.me/submissions/40eec107-827a-414e-b8d3-82a844104197


theorem solution :
    -- -1/4 + 1/10 + 2/100 = (-25 + 10 + 2)/100 = -13/100 < 0!
    (-25 + 10 + 2 : Int) = -13 ∧ (0 : Int) < 13 := by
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

-- Prove2me | solution 1 for QuantumEpigenetics.T28_yamanaka_effective_dilution_shift
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:04:00.706732+00:00
-- url     : https://prove2.me/submissions/87171ae6-da8d-4200-8ce6-aa9c4ac2c867


theorem solution (kappa delta g p S : Int) :
    let dc_rw := kappa * p * (S - p)
    let dc_dil := (delta + g) * S * S
    dc_rw - dc_dil = (kappa * p * (S - p) - delta * S * S) - g * S * S := by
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

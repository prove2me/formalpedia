-- Prove2me | solution 1 for QuantumThermomajorization.thermal_bath_hockey_stick_legendre_gap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:31:49.260557+00:00
-- url     : https://prove2.me/submissions/b300280d-fdc0-46b3-8188-28842d7882f2

theorem solution (Lp Lq tx Ep Eq : Int)
    (hEp : Ep = Lp - tx) (hEq : Lq - tx ≤ Eq) (hviol : Lp < Lq) :
    Lq - Lp ≤ Eq - Ep ∧ 0 < 2 * (Eq - Ep) := by
  omega

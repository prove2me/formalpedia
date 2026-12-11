-- Prove2me | solution 1 for QuantumEntanglementCatalysis.fixed_qubit_catalyst_family_ordering
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:32:40.973843+00:00
-- url     : https://prove2.me/submissions/566e0716-a4ea-48c7-bfd4-2ccb3a69a3e9

theorem solution (a b : Int) (ha : 0 < a) (heta : 25 * a ≤ 2 * b) :
    -- Scale all probabilities by 160*b:
    -- p1c1 = 100*b - 510*a, p1c2 = 60*b - 306*a, p2c1 = 215*a, p3c1 = 190*a,
    -- p2c2 = 129*a, p3c2 = 114*a, p4c1 = 105*a, p4c2 = 63*a
    -- q1c1 = 100*b - 500*a, q1c2 = 60*b - 300*a, q2c1 = 200*a, q3c1 = 200*a,
    -- q2c2 = 120*a, q3c2 = 120*a, q4c1 = 100*a, q4c2 = 60*a
    -- Single-copy violation: S_2(p) - S_2(q) = eta/20 > 0
    (20 * b - 102 * a + 43 * a) - (20 * b - 100 * a + 40 * a) = a ∧
    -- p x c* descending chain:
    (100 * b - 510 * a) > (60 * b - 306 * a) ∧
    (60 * b - 306 * a) > 215 * a ∧
    215 * a > 190 * a ∧ 190 * a > 129 * a ∧ 129 * a > 114 * a ∧ 114 * a > 105 * a ∧ 105 * a > 63 * a ∧
    -- q x c* descending chain:
    (100 * b - 500 * a) > (60 * b - 300 * a) ∧
    (60 * b - 300 * a) > 200 * a ∧
    200 * a > 120 * a ∧ 120 * a > 100 * a ∧ 100 * a > 60 * a := by
  omega

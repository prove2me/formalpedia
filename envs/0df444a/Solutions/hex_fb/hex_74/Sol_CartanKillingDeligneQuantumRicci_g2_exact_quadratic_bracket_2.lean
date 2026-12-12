-- Prove2me | solution 2 for CartanKillingDeligneQuantumRicci.g2_exact_quadratic_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:33:52.901963+00:00
-- url     : https://prove2.me/submissions/65fe74e2-a365-4616-b9db-608bdb8e726b

theorem solution :
    let P (p q : Int) := 240 * p * p - 644 * p * q + 129 * q * q
    161 * 161 - 60 * 129 = 18181 ∧
    P 2180 10000 > 0 ∧
    P 2181 10000 < 0 ∧
    2181 * 120 < 161 * 10000 := by
  decide

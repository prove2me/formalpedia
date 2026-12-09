-- Prove2me | solution 1 for F139HammingRookBoxSNF.hamming_phi_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:36:07.706464+00:00
-- url     : https://prove2.me/submissions/09e70b23-12ce-4074-80c4-a1821d82e41b

theorem solution (d q qdm1 : Int) :
    d * (qdm1 * q) - d * qdm1 = d * qdm1 * (q - 1) := by
  have h1 : d * (qdm1 * q) = (d * qdm1) * q := (Int.mul_assoc d qdm1 q).symm
  have h2 : (d * qdm1) * (q - 1) = (d * qdm1) * q - (d * qdm1) := by
    rw [Int.mul_sub, Int.mul_one]
  omega

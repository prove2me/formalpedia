-- Prove2me | solution 1 for NeighbourlySimplicesUniqueness.k3_m_parity_volume_contradiction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:34:44.538534+00:00
-- url     : https://prove2.me/submissions/99e5e3f4-c04d-409b-9c70-a18c36208c80

theorem solution (m e c22 : Nat)
    (hsum : 2 * m + 2 * e = 6) (hdiv : 12 - e = 4 * c22) (hvol : m ≤ 2) : False := by
  omega

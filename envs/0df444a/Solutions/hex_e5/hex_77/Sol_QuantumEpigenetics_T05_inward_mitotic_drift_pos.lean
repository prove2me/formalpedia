-- Prove2me | solution 1 for QuantumEpigenetics.T05_inward_mitotic_drift_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:59:55.632273+00:00
-- url     : https://prove2.me/submissions/e489ac02-515d-41c3-9efa-becaa25a466d

theorem solution (delta d : Int) (hdel : 0 < delta) (hd : 2 ≤ d) :
    0 < delta * d := by
  exact Int.mul_pos hdel (by omega)

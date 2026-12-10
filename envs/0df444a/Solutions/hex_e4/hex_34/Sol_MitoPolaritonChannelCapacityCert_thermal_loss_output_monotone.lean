-- Prove2me | solution 1 for MitoPolaritonChannelCapacityCert.thermal_loss_output_monotone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:12:16.508927+00:00
-- url     : https://prove2.me/submissions/d27a3877-2203-4dc2-8dfd-7cd20736be4b

theorem solution (e D ns nb : Int)
    (he : 0 < e) (hle : e <= D) (hns : 0 <= ns) (hnb : 0 <= nb) :
    0 <= (D - e) * nb /\
    (D - e) * nb <= e * ns + (D - e) * nb := by
  have h1 : 0 <= (D - e) * nb := Int.mul_nonneg (by omega) hnb
  have h2 : 0 <= e * ns := Int.mul_nonneg (by omega) hns
  exact ⟨h1, by omega⟩

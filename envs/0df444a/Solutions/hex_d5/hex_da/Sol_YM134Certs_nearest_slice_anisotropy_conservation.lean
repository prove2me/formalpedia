-- Prove2me | solution 1 for YM134Certs.nearest_slice_anisotropy_conservation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:29:20.175913+00:00
-- url     : https://prove2.me/submissions/278514b7-ee16-48e8-91a8-549dbd0bd114

theorem solution :
    (5 + 1 + 4 == 10) = true ∧
    (4 == 4) = true ∧
    (10 + 1 + 4 == 15) = true ∧
    (20 + 16 + 4 == 40) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

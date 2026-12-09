-- Prove2me | solution 1 for EquiangularLinesCore.conference_matrix_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:32:51.831334+00:00
-- url     : https://prove2.me/submissions/63174c23-d7cb-4529-a82c-b9957291c905

theorem solution (d : Int) :
    (2 * d) * ((2 * d - 1) - d) = d * ((2 * d - 1) - 1) := by
  have h1 : (2 * d - 1) - d = d - 1 := by omega
  have h2 : (2 * d - 1) - 1 = 2 * (d - 1) := by omega
  rw [h1, h2]
  calc (2 * d) * (d - 1) = 2 * (d * (d - 1)) := Int.mul_assoc 2 d (d - 1)
    _ = (d * (d - 1)) * 2 := Int.mul_comm 2 (d * (d - 1))
    _ = d * ((d - 1) * 2) := Int.mul_assoc d (d - 1) 2
    _ = d * (2 * (d - 1)) := by rw [Int.mul_comm (d - 1) 2]

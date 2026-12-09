-- Prove2me | solution 1 for FrontierF131.hamming_k3_unimodular_elim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:46:58.377619+00:00
-- url     : https://prove2.me/submissions/91c593a7-aa80-4595-9c90-171f7f01a44d

theorem solution :
    let d1 := (1 : Int); let d2 := (1 : Int)
    let b11 := (-2 : Int); let b12 := (-1 : Int)
    let b21 := (-1 : Int); let b22 := (-2 : Int)
    let row0_c1 := d1 - d2
    let row0_c2 := d2
    let row1_c1 := -(b11 - b12)
    let row1_c0 := -(d1 + (b11 - b12))
    let row2_c0 := (d1 + d2) + 0
    let row2_c2 := (b12 + b22) - (b11 + b21) * 0
    row0_c1 = 0 ∧ row0_c2 = 1 ∧ row1_c1 = 1 ∧ row1_c0 = 0 ∧ row2_c0 = 2 ∧ row2_c2 = -3 := by
  decide

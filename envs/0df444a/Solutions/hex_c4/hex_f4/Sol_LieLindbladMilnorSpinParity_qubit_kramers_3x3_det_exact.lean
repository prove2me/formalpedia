-- Prove2me | solution 1 for LieLindbladMilnorSpinParity.qubit_kramers_3x3_det_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:10:01.40207+00:00
-- url     : https://prove2.me/submissions/71795d1d-7950-4fea-aac1-d1789722d647

import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30

open LieLindbladMilnorSpinParity

theorem solution (w1 w2 w3 k : Int) :
    let e2 := w1 * w2 + w2 * w3 + w3 * w1
    let a11 := 2 * w1 * w1 + e2 - 2 * k * w1
    let a22 := 2 * w2 * w2 + e2 - 2 * k * w2
    let a33 := 2 * w3 * w3 + e2 - 2 * k * w3
    let a12 := w1 * w2 - w1 * w3 - w2 * w3
    let a13 := w1 * w3 - w1 * w2 - w2 * w3
    let a23 := w2 * w3 - w1 * w2 - w1 * w3
    let det3 := a11 * (a22 * a33 - a23 * a23) - a12 * (a12 * a33 - a23 * a13) + a13 * (a12 * a23 - a22 * a13)
    det3 = -4 * qubitCubic w1 w2 w3 k := by
  unfold qubitCubic
  grind

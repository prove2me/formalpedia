-- Prove2me | solution 1 for QuantumEcology.T16_sic_povm_frame_inversion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:17:13.565899+00:00
-- url     : https://prove2.me/submissions/76cf5337-1d4b-4e8f-829f-30bb7af2b20d

theorem solution (x1 x2 x3 x4 : Int) :
    let X  := x1 + x2 + x3 + x4
    let Px := x1 + x2 - x3 - x4
    let Py := x1 - x2 + x3 - x4
    let Pz := x1 - x2 - x3 + x4
    (X + Px + Py + Pz = 4 * x1) ∧
    (X + Px - Py - Pz = 4 * x2) ∧
    (X - Px + Py - Pz = 4 * x3) ∧
    (X - Px - Py + Pz = 4 * x4) := by
  intro X Px Py Pz
  dsimp only [X, Px, Py, Pz]
  refine ⟨by omega, by omega, by omega, by omega⟩

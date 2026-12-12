-- Prove2me | solution 1 for BealCycle19.bvy_d3_d9_exact_invariants_and_3torsion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:27:27.013232+00:00
-- url     : https://prove2.me/submissions/ea0d0f30-b269-44b6-a787-89c05ce76de8

theorem solution (u v z : Int) :
    (u + v = 3 * z ^ 3 →
      let a1 := 9 * z
      let a3 := 9 * u
      let b2 := a1 * a1
      let b4 := a1 * a3
      let b6 := a3 * a3
      let c4 := b2 * b2 - 24 * b4
      let c6 := -b2 ^ 3 + 36 * b2 * b4 - 216 * b6
      let m : Int := 0
      c4 = 243 * z * (u + 9 * v) ∧
      c4 ^ 3 - c6 ^ 2 = 1728 * (177147 * u ^ 3 * v) ∧
      (0 : Int) ^ 2 + a1 * 0 * 0 + a3 * 0 = 0 ^ 3 ∧
      (-a3) ^ 2 + a1 * 0 * (-a3) + a3 * (-a3) = 0 ^ 3 ∧
      m ^ 2 + a1 * m - 2 * 0 = 0 ∧
      -(m * (0 - 0) + 0 + a1 * 0 + a3) = -a3 ∧
      (u ≠ 0 → a3 ≠ 0)) ∧
    (u + v = 9 * z ^ 3 →
      let a1 := 9 * z
      let a3 := 3 * u
      let b2 := a1 * a1
      let b4 := a1 * a3
      let b6 := a3 * a3
      let c4 := b2 * b2 - 24 * b4
      let c6 := -b2 ^ 3 + 36 * b2 * b4 - 216 * b6
      let m : Int := 0
      c4 = 81 * z * (u + 9 * v) ∧
      c4 ^ 3 - c6 ^ 2 = 1728 * (2187 * u ^ 3 * v) ∧
      (0 : Int) ^ 2 + a1 * 0 * 0 + a3 * 0 = 0 ^ 3 ∧
      (-a3) ^ 2 + a1 * 0 * (-a3) + a3 * (-a3) = 0 ^ 3 ∧
      m ^ 2 + a1 * m - 2 * 0 = 0 ∧
      -(m * (0 - 0) + 0 + a1 * 0 + a3) = -a3 ∧
      (u ≠ 0 → a3 ≠ 0)) := by
  constructor
  · intro h
    refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by omega⟩
  · intro h
    refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by omega⟩

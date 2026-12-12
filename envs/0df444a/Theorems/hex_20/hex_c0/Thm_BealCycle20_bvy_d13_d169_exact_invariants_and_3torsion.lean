-- Prove2me | Theorems.hex_20.hex_c0.Thm_BealCycle20_bvy_d13_d169_exact_invariants_and_3torsion
-- name    : BealCycle20.bvy_d13_d169_exact_invariants_and_3torsion
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:08:16.389897+00:00
-- url     : https://prove2.me/theorems/20c07527-1c8c-5dbe-88c2-ae8bb759ba21
-- title:
--   Bvy d13 d169 exact invariants and 3torsion: ! ### Theorem 1: Exact Symbolic Invariants & Rational 3-Torsion of E_BVY,13 and E_BVY,169
-- statement:
--   ! ### Theorem 1: Exact Symbolic Invariants & Rational 3-Torsion of E_BVY,13 and E_BVY,169
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BealCycle20.bvy_d13_d169_exact_invariants_and_3torsion` from `BealCycle20.lean` (`ARR-2026-1W1XE3KRCY8648PY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "505-Dimensional Sturm-Bound Eisenstein Reducibility on S_2(Gamma_0(4563))^+ mod 7, Resolution of x^{7r} + y^{7s} = 13^k z^3 (2 | xy) Beyond Bennett-Vatsal-Yazda", AIRR.SCIENCE record ARR-2026-1W1XE3KRCY8648PY, https://airr.science/papers/ARR-2026-1W1XE3KRCY8648PY/ — BealCycle20.lean#L27-L68

import Definitions.hex_84.hex_91.Def_BealCycle20_8648PY

open BealCycle20

theorem BealCycle20.bvy_d13_d169_exact_invariants_and_3torsion (u v z : Int) :
    (u + v = 13 * z ^ 3 →
      let a1 := 39 * z
      let a3 := 169 * u
      let b2 := a1 ^ 2
      let b4 := a1 * a3
      let b6 := a3 ^ 2
      let b8 := a1 ^ 2 * 0 + 0 - 0
      let c4 := b2 ^ 2 - 24 * b4
      let c6 := -(b2 ^ 3) + 36 * b2 * b4 - 216 * b6
      let delta := -(b2 ^ 2 * b8) - 8 * b4 ^ 3 - 27 * b6 ^ 2 + 9 * b2 * b4 * b6
      c4 = 9 * 13 ^ 3 * z * (u + 9 * v) ∧
      delta = 27 * 13 ^ 8 * u ^ 3 * v ∧
      c4 ^ 3 - c6 ^ 2 = 1728 * delta ∧
      (0 : Int) ^ 2 + a1 * 0 * 0 + a3 * 0 = 0 ^ 3 ∧
      (-a3) ^ 2 + a1 * 0 * (-a3) + a3 * (-a3) = 0 ^ 3 ∧
      (3 * (0 : Int) ^ 2 - a1 * 0 = 0 ∧ 2 * (0 : Int) + a1 * 0 + a3 = a3) ∧
      ((0 : Int) ^ 2 + a1 * 0 - 0 - 0 = 0 ∧ -((0 : Int) * 0 + 0) - a1 * 0 - a3 = -a3) ∧
      (u ≠ 0 → a3 ≠ 0)) ∧
    (u + v = 169 * z ^ 3 →
      let a1 := 39 * z
      let a3 := 13 * u
      let b2 := a1 ^ 2
      let b4 := a1 * a3
      let b6 := a3 ^ 2
      let b8 := a1 ^ 2 * 0 + 0 - 0
      let c4 := b2 ^ 2 - 24 * b4
      let c6 := -(b2 ^ 3) + 36 * b2 * b4 - 216 * b6
      let delta := -(b2 ^ 2 * b8) - 8 * b4 ^ 3 - 27 * b6 ^ 2 + 9 * b2 * b4 * b6
      c4 = 9 * 13 ^ 2 * z * (u + 9 * v) ∧
      delta = 27 * 13 ^ 4 * u ^ 3 * v ∧
      c4 ^ 3 - c6 ^ 2 = 1728 * delta ∧
      (0 : Int) ^ 2 + a1 * 0 * 0 + a3 * 0 = 0 ^ 3 ∧
      (-a3) ^ 2 + a1 * 0 * (-a3) + a3 * (-a3) = 0 ^ 3 ∧
      (3 * (0 : Int) ^ 2 - a1 * 0 = 0 ∧ 2 * (0 : Int) + a1 * 0 + a3 = a3) ∧
      ((0 : Int) ^ 2 + a1 * 0 - 0 - 0 = 0 ∧ -((0 : Int) * 0 + 0) - a1 * 0 - a3 = -a3) ∧
      (u ≠ 0 → a3 ≠ 0)) := by sorry

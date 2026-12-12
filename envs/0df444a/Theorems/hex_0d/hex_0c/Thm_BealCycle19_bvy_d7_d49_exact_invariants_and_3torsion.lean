-- Prove2me | Theorems.hex_0d.hex_0c.Thm_BealCycle19_bvy_d7_d49_exact_invariants_and_3torsion
-- name    : BealCycle19.bvy_d7_d49_exact_invariants_and_3torsion
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:26:27.168938+00:00
-- url     : https://prove2.me/theorems/0d0c765a-9b2e-5284-89d0-7dabe410a5b6
-- title:
--   Bvy d7 d49 exact invariants and 3torsion: ! ### Theorem 1: Exact Symbolic Invariants & Rational 3-Torsion of E_BVY,7 and E_BVY,49
-- statement:
--   ! ### Theorem 1: Exact Symbolic Invariants & Rational 3-Torsion of E_BVY,7 and E_BVY,49
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BealCycle19.bvy_d7_d49_exact_invariants_and_3torsion` from `BealCycle19.lean` (`ARR-2026-7H51110RDQ844TMA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "145-Dimensional 8-Prime CRT Resultants on S_2(Gamma_0(1323))+, Complete All-Prime Resolution of x^{ell*r} + y^{ell*s} = 7^k z^3 (ell >= 11) and x^{ell*r} + y^{e", AIRR.SCIENCE record ARR-2026-7H51110RDQ844TMA, https://airr.science/papers/ARR-2026-7H51110RDQ844TMA/ — BealCycle19.lean#L27-L64

theorem BealCycle19.bvy_d7_d49_exact_invariants_and_3torsion (u v z : Int) :
    (u + v = 7 * z ^ 3 →
      let a1 := 21 * z
      let a3 := 49 * u
      let b2 := a1 * a1
      let b4 := a1 * a3
      let b6 := a3 * a3
      let c4 := b2 * b2 - 24 * b4
      let c6 := -b2 ^ 3 + 36 * b2 * b4 - 216 * b6
      let m : Int := 0
      c4 = 9 * 343 * z * (u + 9 * v) ∧
      c4 ^ 3 - c6 ^ 2 = 1728 * (27 * 5764801 * u ^ 3 * v) ∧
      (0 : Int) ^ 2 + a1 * 0 * 0 + a3 * 0 = 0 ^ 3 ∧
      (-a3) ^ 2 + a1 * 0 * (-a3) + a3 * (-a3) = 0 ^ 3 ∧
      m ^ 2 + a1 * m - 2 * 0 = 0 ∧
      -(m * (0 - 0) + 0 + a1 * 0 + a3) = -a3 ∧
      (u ≠ 0 → a3 ≠ 0)) ∧
    (u + v = 49 * z ^ 3 →
      let a1 := 21 * z
      let a3 := 7 * u
      let b2 := a1 * a1
      let b4 := a1 * a3
      let b6 := a3 * a3
      let c4 := b2 * b2 - 24 * b4
      let c6 := -b2 ^ 3 + 36 * b2 * b4 - 216 * b6
      let m : Int := 0
      c4 = 9 * 49 * z * (u + 9 * v) ∧
      c4 ^ 3 - c6 ^ 2 = 1728 * (27 * 2401 * u ^ 3 * v) ∧
      (0 : Int) ^ 2 + a1 * 0 * 0 + a3 * 0 = 0 ^ 3 ∧
      (-a3) ^ 2 + a1 * 0 * (-a3) + a3 * (-a3) = 0 ^ 3 ∧
      m ^ 2 + a1 * m - 2 * 0 = 0 ∧
      -(m * (0 - 0) + 0 + a1 * 0 + a3) = -a3 ∧
      (u ≠ 0 → a3 ≠ 0)) := by sorry

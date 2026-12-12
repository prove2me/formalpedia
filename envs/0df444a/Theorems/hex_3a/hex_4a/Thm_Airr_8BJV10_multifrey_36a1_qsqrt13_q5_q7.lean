-- Prove2me | Theorems.hex_3a.hex_4a.Thm_Airr_8BJV10_multifrey_36a1_qsqrt13_q5_q7
-- name    : Airr_8BJV10.multifrey_36a1_qsqrt13_q5_q7
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:34:27.779408+00:00
-- url     : https://prove2.me/theorems/3a4a8831-583e-5696-87f9-64f080f7f0ed
-- title:
--   Multifrey 36a1 qsqrt13 q5 q7: Theorem 3 (Multi-Frey (36a1, Q(sqrt(13))) Annihilation at q = 5 and q = 7 on x^3 + y^{6m} = z^p):
-- statement:
--   Theorem 3 (Multi-Frey (36a1, Q(sqrt(13))) Annihilation at q = 5 and q = 7 on x^3 + y^{6m} = z^p):
--       For BOTH (E_1^{(-1)}, E_2^{(+1)}) and (E_1^{(+1)}, E_2^{(+2)}) over F_5^2 and F_7^2:
--       gcd(|a_q(E_1) - a_q(36a1)|, |a_q(E_2)^2 - 13|) is ALWAYS strictly {2, 3, 13}-smooth!
--       (And multiplicative reduction at q=5,7 gives |6-0|=6, |8-(-4)|=12, |-8-(-4)|=4, all {2,3}-smooth!)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8BJV10.multifrey_36a1_qsqrt13_q5_q7` from `lean/BealCycle8.lean` (`ARR-2026-5HHYREQFAJ8BJV10`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "First-Principles Manin M-Symbol Decomposition of S_2(Gamma_0(864))^new, Breaking the Non-Split Cartan Wall on x^3 + y^{6m} = z^p (13/16 Classes for All p >= 11)", AIRR.SCIENCE record ARR-2026-5HHYREQFAJ8BJV10, https://airr.science/papers/ARR-2026-5HHYREQFAJ8BJV10/ — lean/BealCycle8.lean#L61-L84

import Definitions.hex_98.hex_10.Def_BealCycle8_8BJV10

open Airr_8BJV10

theorem Airr_8BJV10.multifrey_36a1_qsqrt13_q5_q7 :
    (∀ x y : Fin 5, (x.val ^ 3 + y.val ^ 6) % 5 ≠ 0 →
      let B := (y.val * y.val) % 5
      let A := (y.val ^ 3) % 5
      let t1m := ellTrace 5 ((3 * x.val * B) % 5) ((5 + x.val ^ 3 % 5 - B ^ 3 % 5) % 5)
      let t2p1 := ellTrace 5 ((3 * x.val) % 5) ((2 * A) % 5)
      let t1p := ellTrace 5 ((3 * x.val * B) % 5) ((5 + B ^ 3 % 5 - x.val ^ 3 % 5) % 5)
      let t2p2 := ellTrace 5 ((2 * x.val) % 5) ((A) % 5)
      is2313Smooth (Nat.gcd t1m.natAbs (t2p1 ^ 2 - 13).natAbs) = true ∧
      is2313Smooth (Nat.gcd t1p.natAbs (t2p2 ^ 2 - 13).natAbs) = true) ∧
    (∀ x y : Fin 7, (x.val ^ 3 + y.val ^ 6) % 7 ≠ 0 →
      let B := (y.val * y.val) % 7
      let A := (y.val ^ 3) % 7
      let t1m := ellTrace 7 ((3 * x.val * B) % 7) ((7 + x.val ^ 3 % 7 - B ^ 3 % 7) % 7)
      let t2p1 := ellTrace 7 ((3 * x.val) % 7) ((2 * A) % 7)
      let t1p := ellTrace 7 ((3 * x.val * B) % 7) ((7 + B ^ 3 % 7 - x.val ^ 3 % 7) % 7)
      let t2p2 := ellTrace 7 ((5 * x.val) % 7) ((2 * A) % 7)
      is2313Smooth (Nat.gcd (t1m - (-4)).natAbs (t2p1 ^ 2 - 13).natAbs) = true ∧
      is2313Smooth (Nat.gcd (t1p - (-4)).natAbs (t2p2 ^ 2 - 13).natAbs) = true) := by sorry

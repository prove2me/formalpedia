-- Prove2me | Theorems.hex_0b.hex_91.Thm_DephasingAugmentedBsm_thm17_qn_uniform_O1_healing_all_n
-- name    : DephasingAugmentedBsm.thm17_qn_uniform_O1_healing_all_n
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:02:59.080475+00:00
-- url     : https://prove2.me/theorems/0b916c56-aae1-52c1-ae1a-8542b8ee2d75
-- title:
--   Thm17 qn uniform O1 healing all n: Theorem 17 (Uniform n-Independent O(1) Dephasing Healing of L_{Q_n}(a, b; g) for ALL n >= 3):
-- statement:
--   Theorem 17 (Uniform n-Independent O(1) Dephasing Healing of L_{Q_n}(a, b; g) for ALL n >= 3):
--       Although the dephasing-free Cartan critical ratio `(b/a)_c(n) = 2^{n-2}/(2^{n-2}-1) = 2^n/(2^n-4) -> 1`
--       collapses exponentially with `n` (`n >= 3`), substituting the SINGLE n-independent uniform rate
--         `g_unif = b*(b - a) / (2*(a + 3*b))`
--       into `qnCartanQuad` (cleared by `4*(a + 3*b)^2`) yields a strictly positive sum for EVERY
--       `n >= 3` (`N2 = 2^n >= 8`) and EVERY `b > a > 0`!
--       Proof in 1 line: the linear `g` term alone equals `N2*n*a*b*(b-a)`, already exceeding the
--       negative constant term by `+4*n*a*b^2 > 0`, plus the strictly positive `g^2` term!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DephasingAugmentedBsm.thm17_qn_uniform_O1_healing_all_n` from `lean/DephasingAugmentedAsymmetricBsm.lean` (`ARR-2026-6S8P655C6N8GM9P2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Dephasing-Augmented Asymmetric Quantum Bochner-Sherman-Morrison Master Equation: Exact Curvature of Generalized Depolarizing Semigroups, the Thermal Qubit A", AIRR.SCIENCE record ARR-2026-6S8P655C6N8GM9P2, https://airr.science/papers/ARR-2026-6S8P655C6N8GM9P2/ — lean/DephasingAugmentedAsymmetricBsm.lean#L351-L386

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem DephasingAugmentedBsm.thm17_qn_uniform_O1_healing_all_n (N2 n a b : Int)
    (hN2 : 8 ≤ N2) (hn : 3 ≤ n) (ha : 0 < a) (hab : a < b) :
    -- Evaluate cleared `4*(a+3b)^2 * qnCartanQuad(N2, n, a, b, b*(b-a)/(2*(a+3b)))`:
    let D := 2 * (a + 3 * b)
    let G := b * (b - a)
    let val := (N2 + 2) * (a + 3 * b) * G ^ 2
             + 2 * N2 * n * a * (a + 3 * b) * G * D
             - n * a * b * ((N2 - 4) * b - N2 * a) * D ^ 2
    0 < val := by sorry

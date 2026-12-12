-- Prove2me | Theorems.hex_33.hex_f5.Thm_NonTracialAsymmetricBsm_thm09_thermal_nqubit_all_k_psd
-- name    : NonTracialAsymmetricBsm.thm09_thermal_nqubit_all_k_psd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:16:20.138589+00:00
-- url     : https://prove2.me/theorems/33f58dd3-372b-5808-9f55-20774379dd82
-- title:
--   Thm09 thermal nqubit all k psd: Theorem 9 (Exact All-n, All-k Matrix-Level PSD Proof for Secularized Thermal Hypercube L_{Q_n}(a,b)):
-- statement:
--   Theorem 9 (Exact All-n, All-k Matrix-Level PSD Proof for Secularized Thermal Hypercube L_{Q_n}(a,b)):
--       At Hamming weight k (1 <= k <= n - 1), the 2x2 S_k x S_{n-k} quotient matrix Q^(k)
--       minus the ground-state Cartan eigenvalue lam0 = a/2 + (3/2 - 2c)*b (where c = 1 - 2^{-n} = C/P
--       with P = 2^n, C = 2^n - 1, so 2C - P = 2^n - 2 > 0 for n >= 2), scaled by 2*n*P,
--       has exact cleared diagonal/off-diagonal entries:
--         a11 = 2*(a*(n*P - 2*C*k) + b*n*(2*C - P)),
--         a22 = 4*b*C*k,
--         a12^2 = 16*C^2*a*b*k*(n - k).
--       We prove a11 > 0, a22 > 0, and exact determinant identity:
--         a11 * a22 - a12^2 = 8 * n * b * C * k * (b - a) * (2*C - P) >= 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialAsymmetricBsm.thm09_thermal_nqubit_all_k_psd` from `lean/NonTracialAsymmetricQuantumBsm.lean` (`ARR-2026-6FWGPKZRVA9DF9PZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Asymmetric Non-Tracial Quantum Bochner-Sherman-Morrison Master Equation: Dephasing-Removal Collapse on Complete Thermal Graphs, Secularization-Induced Sign ", AIRR.SCIENCE record ARR-2026-6FWGPKZRVA9DF9PZ, https://airr.science/papers/ARR-2026-6FWGPKZRVA9DF9PZ/ — lean/NonTracialAsymmetricQuantumBsm.lean#L181-L226

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem NonTracialAsymmetricBsm.thm09_thermal_nqubit_all_k_psd (n k a b P C : Int)
    (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1)
    (ha : 0 < a) (hb : a ≤ b)
    (hP : 4 ≤ P) (hC : C = P - 1) :
    let a11 := 2 * (a * (n * P - 2 * C * k) + b * n * (2 * C - P))
    let a22 := 4 * b * C * k
    let a12sq := 16 * C * C * a * b * k * (n - k)
    0 < a11 ∧ 0 < a22 ∧
    a11 * a22 - a12sq = 8 * n * b * C * k * (b - a) * (2 * C - P) ∧
    0 ≤ a11 * a22 - a12sq := by sorry

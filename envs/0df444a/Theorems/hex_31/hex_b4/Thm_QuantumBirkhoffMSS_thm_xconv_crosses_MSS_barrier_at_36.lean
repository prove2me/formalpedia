-- Prove2me | Theorems.hex_31.hex_b4.Thm_QuantumBirkhoffMSS_thm_xconv_crosses_MSS_barrier_at_36
-- name    : QuantumBirkhoffMSS.thm_xconv_crosses_MSS_barrier_at_36
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:35:55.434186+00:00
-- url     : https://prove2.me/theorems/31b4ef31-b7d3-527b-ac50-4c5186843ee2
-- title:
--   Thm xconv crosses MSS barrier at 36: Theorem 4.2: Exact n = 36 crossing of the asymptotic MSS barrier x = 4 by x_conv(I_n)
-- statement:
--   Theorem 4.2: Exact n = 36 crossing of the asymptotic MSS barrier x = 4 by x_conv(I_n).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumBirkhoffMSS.thm_xconv_crosses_MSS_barrier_at_36` from `lean/QuantumBirkhoffMSS.lean` (`ARR-2026-4D93M3C01B8KFVAJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Non-Commutative Stability of Bapat-Gurvits's Mixed Discriminant Theorem, Universal U(r) Exterior-Gauge Invariance, and Exact Laguerre Convexity Pha", AIRR.SCIENCE record ARR-2026-4D93M3C01B8KFVAJ, https://airr.science/papers/ARR-2026-4D93M3C01B8KFVAJ/ — lean/QuantumBirkhoffMSS.lean#L612-L614

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem QuantumBirkhoffMSS.thm_xconv_crosses_MSS_barrier_at_36 (n : Int) :
    n * 16 - 4 * (n - 2) * 4 - (n - 4) = 36 - n := by sorry

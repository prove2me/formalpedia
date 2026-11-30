-- Prove2me | Theorems.hex_1b.hex_65.Thm_MetricSelfDualCompletion_Completion_Host_AG_f256_pow_root
-- name    : MetricSelfDualCompletion.Completion.Host.AG.f256_pow_root
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:41:05.918031+00:00
-- url     : https://prove2.me/theorems/1b65cce8-cc31-5f6d-8adf-b5b338387b2a
-- title:
--   $Q^*$-th roots in $\mathbb F_{256}$
-- statement:
--   Inverse of the $Q^*$-th power map on $\mathbb F_{256}$.
--
--   For every $\kappa\ge 0$ and every $y\in\mathbb F_{256}$,
--   $$\bigl(y^{16^{\kappa\bmod 2}}\bigr)^{16^{\kappa}}=y\qquad\text{and}\qquad \bigl(y^{16^{\kappa}}\bigr)^{16^{\kappa\bmod 2}}=y .$$
--   So $y\mapsto y^{16^{\kappa\bmod 2}}$ is the inverse of the Frobenius power $y\mapsto y^{Q^*}$ with $Q^*=16^{\kappa}$. The reason is that $y^{256}=y$ on $\mathbb F_{256}$, and $16^{\kappa\bmod 2}\cdot16^{\kappa}$ is an even power of $16$, hence a power of $256$.
--
--   This is how the explicit AG generators extract a $Q^*$-th root. The value of the Cartier image $C(\pi)$ at a rational point is the $Q^*$-th root of a computable finite sum, and this lemma lets the algorithm and the definition `agRow` compute that root as the power $16^{\kappa\bmod 2}$.
-- source:
--   Lidl–Niederreiter, Finite Fields, Thm 2.8 (x^{q}=x on F_q) applied with q=256; used for Cartier values as in Chao–Liu–Li–Ma–Wang, Quasilinear Encoding via Short Cartier Bases, §3

import Mathlib
import Definitions.hex_80.hex_10.Def_QEC_Coding_FiniteFieldMultiplication_Field

namespace MetricSelfDualCompletion.Completion.Host.AG
open QEC.Coding
theorem f256_pow_root (κ : ℕ) (y : F256) :
    (y ^ (16 ^ (κ % 2))) ^ (16 ^ κ) = y ∧ (y ^ (16 ^ κ)) ^ (16 ^ (κ % 2)) = y := by sorry
end MetricSelfDualCompletion.Completion.Host.AG

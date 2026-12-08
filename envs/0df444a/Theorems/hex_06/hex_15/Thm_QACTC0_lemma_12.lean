-- Prove2me | Theorems.hex_06.hex_15.Thm_QACTC0_lemma_12
-- name    : QACTC0.lemma_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:19:24.380665+00:00
-- url     : https://prove2.me/theorems/061595a8-4e41-5159-a7f0-8538f7a41a01
-- title:
--   Lemma 12 — $\mathrm{Th}_{\ge k}\in\mathsf{EQAC}^0$ for $k\le\mathrm{polylog}(n)$
-- statement:
--   **Lemma 12.** Let $c\in\mathbb N$ and let $k(n)\le(\lfloor\log_2 n\rfloor+1)^c$ for every $n$. Then the family $x\mapsto\mathrm{Th}_{\ge k(n)}(x)$, $x\in\{0,1\}^n$, is in $\mathsf{EQAC}^0$.
--
--   Differences from the source:
--   - reading: $k\le\mathrm{polylog}(n)$ → any threshold function $k(n)\le(\lfloor\log_2 n\rfloor+1)^c$ of the input length; reason: polylog is a fixed power of $\log n$; the $+1$ avoids $\log 1=0$
--   - encoding: a Boolean function $f:\{0,1\}^n\to\{0,1\}$ in a constant-depth polynomial-size statement → a family `f : (n : ℕ) → (Fin n → Bool) → Bool`, constants chosen before $n$; reason: standing assumption of the paper (pp. 8–10); same instances
--   - encoding: $\mathsf{EQAC}^0$ (p. 10) → `InEQAC0`: constant depth, at most $K(n+1)^K$ qubits, exact computation from $|0\rangle$ ancillas; reason: the paper's class in the CZ model with a qubit bound at fixed depth
-- source:
--   Grier, Morris, Wu, QAC⁰ Contains TC⁰ (with Many Copies of the Input), arXiv:2601.03243v1, Lemma 12, p. 12

import Mathlib
import Definitions.hex_39.hex_fc.Def_QACTC0_QACProb
import Definitions.hex_97.hex_91.Def_QACTC0_BoolFns

set_option autoImplicit false
open GeoQAC GeoQAC.Supplement QACTC0 Matrix
open DHRUniq (IsUnitVec)

namespace QACTC0

/-- **Lemma 12** (arXiv:2601.03243v1, p. 12). If `k ≤ polylog(n)`, then `Th_{≥k}` is in `EQAC⁰`:
for every exponent `c` and every threshold `k(n) ≤ (⌊log₂ n⌋ + 1)^c`, the family
`x ↦ Th_{≥k(n)}(x)` is in `EQAC⁰`. -/
theorem lemma_12 (c : ℕ) (k : ℕ → ℕ) (hk : ∀ n, k n ≤ (Nat.log 2 n + 1) ^ c) :
    InEQAC0 (fun n x => thFn n (k n) x) := by sorry

end QACTC0

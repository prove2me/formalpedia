-- Prove2me | Theorems.hex_11.hex_b7.Thm_OptDQI_theorem_D_6
-- name    : OptDQI.theorem_D_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:51.717561+00:00
-- url     : https://prove2.me/theorems/11b79455-4516-5dad-b0e6-a21c6bd79484
-- title:
--   Theorem D.6 — the Half-PEEA takes at most $6\lceil n/2\rceil$ cycles, and this is attained
-- statement:
--   Over a finite field $\mathbb F_q$, the maximum number of cycles required by the optimized synchronized Half-PEEA on inputs with $\deg B<\deg A=n$ is
--
--   $$
--   T_{\max}=6\lceil n/2\rceil:
--   $$
--
--   every such input takes at most $6\lceil n/2\rceil$ cycles, and some input takes exactly $6\lceil n/2\rceil$.
--
--   This fixes the length of the synchronized reversible half-GCD used for Reed–Solomon decoding in DQI.
--
--   Differences from the source:
--   - encoding: "the maximum is $6\lceil n/2\rceil$" → upper bound for every input and attainment by some input; reason: the meaning of a maximum
--   - encoding: $\lceil n/2\rceil$, $\lfloor n/2\rfloor$ → `(n + 1) / 2`, `n / 2` in ℕ; reason: natural-number division; same values
--   - encoding: the number of iterations $k$ of the run → any $k$ with `IsHalfRun A B k`; reason: the predicate determines $k$ uniquely
--   - encoding: $\deg 0=-1$, remainders $R_{-1}=A$, $R_0=B$, $R_i$ → integer degree `degZ` with `degZ 0 = -1`; `peeaSeq A B j` is $R_{j-1}$; reason: Lean index shift and the paper's degree convention; same instances
-- source:
--   Khattar, Shutty, Gidney, Zalcman, Yosri, Maslov, Babbush, Jordan, Verifiable Quantum Advantage via Optimized DQI Circuits, arXiv:2510.10967v2, p. 50, Section D 2 and Theorem D.6

import Mathlib
import Definitions.hex_81.hex_b7.Def_OptDQI_PEEA

namespace OptDQI

open Polynomial

/-- Theorem D.6 (Cycle Bound for Half PEEA; arXiv:2510.10967v2, p. 50). Over a finite field $\mathbb F_q$
and for every $n$, the maximum number of cycles of the optimized synchronized Half-PEEA on inputs with
$\deg B < \deg A = n$ is $T_{\max} = 6 \lceil n/2 \rceil$: every such input takes at most
$6\lceil n/2\rceil$ cycles, and some input attains it. ($\lceil n/2 \rceil = (n+1)/2$ in `ℕ`.) -/
theorem theorem_D_6 {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    (∀ A B : F[X], degZ A = n → degZ B < n → ∀ k : ℕ, IsHalfRun A B k →
      halfCycles A B k ≤ 6 * (((n + 1) / 2 : ℕ) : ℤ)) ∧
    (∃ A B : F[X], degZ A = n ∧ degZ B < n ∧
      ∃ k : ℕ, IsHalfRun A B k ∧ halfCycles A B k = 6 * (((n + 1) / 2 : ℕ) : ℤ)) := by sorry

end OptDQI

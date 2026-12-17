-- Prove2me | Theorems.hex_2f.hex_56.Thm_OptDQI_lemma_D_2
-- name    : OptDQI.lemma_D_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:34.45749+00:00
-- url     : https://prove2.me/theorems/2f5661a0-57d3-5fe5-9718-9ad111acae8c
-- title:
--   Lemma D.2 — PEEA constraints $k\le D_k$, $k\le S_k$, $D_k=n-\deg R_{k-1}$, $S_k=\deg B-\deg R_k$
-- statement:
--   Let $A,B$ be polynomials over a finite field with $n=\deg A$ and $\deg B<n$ ($\deg0=-1$), and suppose the PEEA performs $k$ iterations. Then
--
--   $$
--   k\le D_k,\qquad k\le S_k,\qquad D_k=n-\deg R_{k-1},\qquad S_k=\deg B-\deg R_k.
--   $$
--
--   In particular, for the Full PEEA on coprime inputs ($k$ the number of iterations until $R_k=0$), $D_k=n$ and $S_k\le n$.
--
--   These constraints bound the cycle count of Lemma D.4 in Theorems D.5 and D.6.
--
--   Differences from the source:
--   - generalization: $k$ the total number of iterations of a run → any number $k$ of performed iterations ($R_0,\dots,R_{k-1}\ne0$); reason: the four constraints hold after every iteration; the total number of iterations of a Full or Half run is a special case
--   - encoding: $\deg 0=-1$, remainders $R_{-1}=A$, $R_0=B$, $R_i$ → integer degree `degZ` with `degZ 0 = -1`; `peeaSeq A B j` is $R_{j-1}$; reason: Lean index shift and the paper's degree convention; same instances
-- source:
--   Khattar, Shutty, Gidney, Zalcman, Yosri, Maslov, Babbush, Jordan, Verifiable Quantum Advantage via Optimized DQI Circuits, arXiv:2510.10967v2, p. 49, Lemma D.2

import Mathlib
import Definitions.hex_81.hex_b7.Def_OptDQI_PEEA

namespace OptDQI

open Polynomial

/-- Lemma D.2 (PEEA Constraints; arXiv:2510.10967v2, p. 49). Let $A, B$ be polynomials over a finite field
with $n = \deg A$ and $\deg B < n$ ($\deg 0 = -1$), and let $k$ iterations of the PEEA be performed
($R_0, \dots, R_{k-1} \ne 0$). Then $k \le D_k$, $k \le S_k$, $D_k = n - \deg R_{k-1}$ and
$S_k = \deg B - \deg R_k$. In particular, for the Full PEEA on coprime inputs ($k$ the number of iterations
until $R_k = 0$), $D_k = n$ and $S_k \le n$. -/
theorem lemma_D_2 {F : Type*} [Field F] [Fintype F] (A B : F[X]) (n : ℕ)
    (hA : degZ A = n) (hB : degZ B < n) (k : ℕ) (hrun : ∀ i < k, peeaSeq A B (i + 1) ≠ 0) :
    ((k : ℤ) ≤ Dsum A B k ∧ (k : ℤ) ≤ Ssum A B k ∧
      Dsum A B k = n - degZ (peeaSeq A B k) ∧
      Ssum A B k = degZ B - degZ (peeaSeq A B (k + 1))) ∧
    (IsCoprime A B → IsFullRun A B k → Dsum A B k = n ∧ Ssum A B k ≤ n) := by sorry

end OptDQI

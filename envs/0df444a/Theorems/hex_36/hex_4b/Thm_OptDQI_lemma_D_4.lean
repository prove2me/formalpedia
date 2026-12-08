-- Prove2me | Theorems.hex_36.hex_4b.Thm_OptDQI_lemma_D_4
-- name    : OptDQI.lemma_D_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:49.375142+00:00
-- url     : https://prove2.me/theorems/364b4c2a-b7df-5598-9c28-9a3d647c45cd
-- title:
--   Lemma D.4 — total cost $T=3D_k+S_k-d_k+2k+1$
-- statement:
--   Let $A,B$ be polynomials over a finite field with $\deg B<\deg A$. The total number of cycles required to complete $k$ iterations of the optimized synchronized PEEA is
--
--   $$
--   T=\sum_{i=1}^kT_i=3D_k+S_k-d_k+2k+1.
--   $$
--
--   Theorems D.5 and D.6 maximise this cost function subject to the constraints of Lemma D.2.
--
--   Differences from the source:
--   - encoding: "iteration $i$" / "$k$ iterations" of the PEEA → hypotheses $\deg B<\deg A$ and $R_0,\dots,R_{k-1}\ne0$; reason: exactly the conditions under which those iterations are performed (division by a nonzero $R_{i-1}$); same instances
--   - encoding: $\deg 0=-1$, remainders $R_{-1}=A$, $R_0=B$, $R_i$ → integer degree `degZ` with `degZ 0 = -1`; `peeaSeq A B j` is $R_{j-1}$; reason: Lean index shift and the paper's degree convention; same instances
-- source:
--   Khattar, Shutty, Gidney, Zalcman, Yosri, Maslov, Babbush, Jordan, Verifiable Quantum Advantage via Optimized DQI Circuits, arXiv:2510.10967v2, p. 50, Lemma D.4

import Mathlib
import Definitions.hex_81.hex_b7.Def_OptDQI_PEEA

namespace OptDQI

open Polynomial

/-- Lemma D.4 (Total Cost Function; arXiv:2510.10967v2, p. 50). For polynomials $A, B$ over a finite field
with $\deg B < \deg A$, the total number of cycles of $k$ performed PEEA iterations
($R_0, \dots, R_{k-1} \ne 0$) is $T = \sum_{i=1}^k T_i = 3 D_k + S_k - d_k + 2k + 1$. -/
theorem lemma_D_4 {F : Type*} [Field F] [Fintype F] (A B : F[X]) (hAB : degZ B < degZ A)
    (k : ℕ) (hrun : ∀ j < k, peeaSeq A B (j + 1) ≠ 0) :
    fullCycles A B k = 3 * Dsum A B k + Ssum A B k - quotDeg A B k + 2 * k + 1 := by sorry

end OptDQI

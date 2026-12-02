-- Prove2me | Theorems.hex_37.hex_a7.Thm_SparseSDP_TwoSided_lanczosProg_implementation
-- name    : SparseSDP.TwoSided.lanczosProg_implementation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T15:24:40.943917+00:00
-- url     : https://prove2.me/theorems/37a7158b-9523-5408-89cc-c54ce6f335e7
-- title:
--   Algorithm 4: exact product substitution and charged Lánczos cost
-- statement:
--   Let $K$ be a real $d\times d$ matrix with $d\ge1$, and let a charged matrix-vector routine return exactly $Kv$, consume no tape slots, and charge at most $T_K\ge0$ operations for every vector and initial state. For every start vector $u$ and positive iteration budget $q$, the concrete Lánczos exponential program has the same output as its canonical exact-product implementation, consumes no random tape slots, and charges at most
--
--   $$
--   32\left(q(T_K+d)+q^2\right)
--   $$
--
--   additional operations. The conclusions hold on every tape and from every cursor and counter, including early breakdown. This supplies the implementation and cost interface for Algorithm 4, independently of the separate spectral approximation guarantee.
-- source:
--   Brandão, Dalzell, Gilyén, Vasconcelos, Solving Sparse SDPs in Sublinear Time, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/197.pdf, Algorithm 4, p. 25, Fact 4.2 cost clause, pp. 26–27, and Section 7.8, Eq. (355), p. 62. The exact operation count is a refinement for the published charged program.

import Mathlib
import Definitions.hex_42.hex_5d.Def_SparseSDP_TwoSided_lanczosProg
open Matrix

theorem SparseSDP.TwoSided.lanczosProg_implementation {d : ℕ} (hd : 1 ≤ d)
    (K : SparseSDP.TwoSided.Mat d)
    (mv : SparseSDP.TwoSided.Vec d → SparseSDP.TwoSided.Prog (SparseSDP.TwoSided.Vec d))
    (TK : ℝ) (hTK : 0 ≤ TK) (hmv : SparseSDP.TwoSided.Implements mv K TK)
    (u : SparseSDP.TwoSided.Vec d) (q : ℕ) (hq : 1 ≤ q) :
    ∀ (tape : SparseSDP.TwoSided.Tape) (cur cnt : ℕ),
      ((SparseSDP.TwoSided.lanczosProg mv u q).exec tape cur cnt).1 =
        (SparseSDP.TwoSided.lanczosExp K u q,cur) ∧
      (((SparseSDP.TwoSided.lanczosProg mv u q).exec tape cur cnt).2 : ℝ) ≤
        cnt+32*((q : ℝ)*(TK+d)+(q : ℝ)^2) := by sorry

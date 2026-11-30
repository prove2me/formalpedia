-- Prove2me | Theorems.hex_15.hex_fc.Thm_MaoLowDegree_Counterexample_tl_sampler
-- name    : MaoLowDegree.Counterexample.tl_sampler
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:17:51.765057+00:00
-- url     : https://prove2.me/theorems/15fc258c-2cc8-5cdf-84ed-bdc36445feaf
-- title:
--   Exact advice sampler for the tensor planted law
-- statement:
--   Fix $r\ge1$. There is a bit program $S$ with positive word factor and an advice encoding of tensor data $D$ (block size $m$, dimension $K$, latent points, coefficient tensors) such that:
--
--   1. the advice has length $O(nm+Km^r+K+m+1)$;
--   2. whenever $m\le n+1$ and $K\le (n+1)^r$, the expected running time on input $1^n$ is at most $C(n+1)^p$ for fixed $C,p$;
--   3. whenever $m\le n+1$ and $K\le (n+1)^r$, for every graph $Y$ the probability that $S$ outputs the edge list of $Y$ equals the mass of $Y$ under the planted law with vertex vectors $v_i=\phi(x_i)$, uniform alternating form and uniform vertex relabeling.
--
--   With $m=O(\log n)$ and $K\le m^r$ this gives the sampling claim of Theorem 1.2: advice $O(n\log n+(\log n)^{2r})$ and expected polynomial time.
-- source:
--   Mao, The Polynomial-Time Low-Degree Conjecture is False, STOC 2027 submission #509, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/509.pdf, proof of Theorem 1.2, sampling claim, pp.14-15

import Definitions.hex_14.hex_eb.Def_MaoLowDegree_TL_Spec
import Definitions.hex_6f.hex_04.Def_MaoLowDegree_TL_DSL

open Classical Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace MaoLowDegree.Counterexample

theorem tl_sampler (r : ℕ) (hr : 1 ≤ r) :
    ∃ S : BitProgram, 0 < S.wordFactor ∧ ∃ enc : (n : ℕ) → TData r n → List Bool,
      (∃ C : ℕ, ∀ n : ℕ, ∀ D : TData r n,
        (enc n D).length ≤ C * (n * D.m + D.K * D.m ^ r + D.K + D.m + 1)) ∧
      (∃ C p : ℕ, 0 < C ∧ ∀ n : ℕ, ∀ D : TData r n, D.m ≤ n + 1 → D.K ≤ (n + 1) ^ r →
        expectedSteps S n (unaryInput n) (enc n D) ≤ ((C * (n + 1) ^ p : ℕ) : ℝ≥0∞)) ∧
      ∀ n : ℕ, ∀ D : TData r n, D.m ≤ n + 1 → D.K ≤ (n + 1) ^ r → ∀ Y : Graph n,
        outputMass S n (unaryInput n) (enc n D) (graphBits Y) = vecLaw D.vecs Y := by sorry

end MaoLowDegree.Counterexample

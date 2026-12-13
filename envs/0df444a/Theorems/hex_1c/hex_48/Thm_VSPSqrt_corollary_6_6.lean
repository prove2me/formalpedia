-- Prove2me | Theorems.hex_1c.hex_48.Thm_VSPSqrt_corollary_6_6
-- name    : VSPSqrt.corollary_6_6
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T19:42:49.047095+00:00
-- url     : https://prove2.me/theorems/1c4817d0-65fe-5d42-b8c5-56a8ec63fecc
-- title:
--   Corollary 6.6 — complex split bound
-- statement:
--   Let $T$ be a complex tensor of order $k\ge2$ on $\mathbb C^N$, and $W=Y+iZ$ with $Y,Z$ independent standard Gaussian vectors in $\mathbb R^N$. For every $s\ge2$,
--   $$\Lambda_s(T):=\bigl\|\langle T,W^{\otimes k}\rangle\bigr\|_s\le8^kk^{k/2}\Bigl(s^{k/4}\|T\|_{\rm HS}+k^{(k-1)/2}\max_{J\in\mathcal P(k)}s^{|J|/2}\|T\|_J\Bigr).$$
--
--   This is the form of the split bound used for the bulk in Section 7.
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 6, Corollary 6.6, p. 20

import Mathlib
import Definitions.hex_5e.hex_ee.Def_VSPSqrt_Tensor

open MeasureTheory ProbabilityTheory Complex

namespace VSPSqrt
theorem corollary_6_6 (N k : ℕ) (hk : 2 ≤ k) (T : Tensor ℂ k (fun _ => N)) (s : ℝ)
    (hs : 2 ≤ s) :
    eLpNorm (fun q : Vec N × Vec N => cTensorEval T q.1 q.2) (ENNReal.ofReal s)
        ((gaussVec N).prod (gaussVec N)) ≤
      ENNReal.ofReal (8 ^ k * (k : ℝ) ^ ((k : ℝ) / 2) *
        (s ^ ((k : ℝ) / 4) * hsNorm T + (k : ℝ) ^ (((k : ℝ) - 1) / 2) * maxPartTerm T s)) := by sorry
end VSPSqrt

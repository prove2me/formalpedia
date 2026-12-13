-- Prove2me | Theorems.hex_21.hex_2d.Thm_VSPSqrt_lemma_3_6
-- name    : VSPSqrt.lemma_3_6
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T19:40:11.310207+00:00
-- url     : https://prove2.me/theorems/212dbf72-6b09-5b17-925f-d852e5927cad
-- title:
--   Lemma 3.6 — crude Gaussian bound
-- statement:
--   There is an absolute constant $C>0$ such that for all $n$ and all $k\ge1$:
--
--   1. For every rectangle $R=A\times B$ with $\gamma_n(A)>0$ and $\mathrm{GOE}(n)(B)>0$, with surprises $a=\log(1/\gamma_n(A))$ and $b=\log(1/\mathrm{GOE}(n)(B))$,
--   $$\bigl|\mathbb E[F_k\mid R]\bigr|\le\bigl(C(a+b+k)\bigr)^{3k/2}.$$
--   2. Consequently, for every $d$,
--   $$\mathcal B_k(d)\le C^k(d+k)^{3k/2}.$$
--
--   This weaker bound handles the large-degree range $\sqrt d<k\le d$ in the proof of Theorem 1.1.
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 3.3, Lemma 3.6, p. 11

import Mathlib
import Definitions.hex_22.hex_7c.Def_VSPSqrt_Gaussian

open MeasureTheory ProbabilityTheory Complex

namespace VSPSqrt
theorem lemma_3_6 :
    ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 1 ≤ k →
      (∀ (A : Set (Vec n)) (B : Set (Mat n)), MeasurableSet A → MeasurableSet B →
        0 < gaussVec n A → 0 < goe n B →
          ‖(1 / ((gaussVec n A).toReal * (goe n B).toReal)) •
              ∫ p in A ×ˢ B, Fk k n p.1 p.2 ∂(gaussPair n)‖ ≤
            (C * (Real.log (1 / (gaussVec n A).toReal) + Real.log (1 / (goe n B).toReal) + k)) ^
              ((3 : ℝ) * k / 2)) ∧
      ∀ d : ℕ, partitionBound n k d ≤
        ENNReal.ofReal (C ^ k * ((d : ℝ) + k) ^ ((3 : ℝ) * k / 2)) := by sorry
end VSPSqrt

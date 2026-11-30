-- Prove2me | Theorems.hex_17.hex_ba.Thm_FoundationsML_MultiClass_branching_program_index_net_exists
-- name    : FoundationsML.MultiClass.branching_program_index_net_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:37:51.57001+00:00
-- url     : https://prove2.me/theorems/17ba4ae0-cc3a-5b67-bfd5-0ac06c5a7f32
-- title:
--   Existence of a $(\theta,\varepsilon)$-net for an index function with $w\le4+3\ln(1/\theta)/\varepsilon$ (Mansour–McAllester, Lemma 4)
-- statement:
--   This is Lemma 4 of Mansour and McAllester, *Boosting Using Branching Programs* (COLT 2000). It is the discretization step that lets a greedy branching-program learner merge nodes with similar label frequencies while losing only a factor $1+\varepsilon$ in the splitting index.
--
--   An **index function** is a continuous $I:[0,1]\to[0,1]$ with $I(0)=I(1)=0$, $I(q)\ge\min(q,1-q)$, nondecreasing on $[0,\tfrac12]$ and nonincreasing on $[\tfrac12,1]$. Examples are the Gini index $4q(1-q)$ and the Kearns–Mansour index $2\sqrt{q(1-q)}$.
--
--   For a grid $0=u_0<u_1<\dots<u_w=1$, the bucket of $\hat q$ is the cell $[u_{i-1},u_i]$ that contains it, and
--   $$
--   I^+(\hat q)=\max_{x\in[u_{i-1},u_i]}I(x)
--   $$
--   is the worst index value in that bucket. The grid is a **$(\theta,\varepsilon)$-net** if $I^+(\hat q)\le\max\bigl(\theta,(1+\varepsilon)I(\hat q)\bigr)$ for every $\hat q\in[0,1]$.
--
--   **Lemma.** For every index function $I$, every $\theta\in(0,1]$ and every $\varepsilon\in(0,\tfrac12]$, there is a $(\theta,\varepsilon)$-net with
--   $$
--   w\ \le\ 4+\frac{3\ln(1/\theta)}{\varepsilon}.
--   $$
--
--   In the algorithm of the source, the nodes at each depth are the buckets of such a net, with $w_{j+1}=O\bigl(\tfrac1\varepsilon\ln\tfrac1{I(T_j)}\bigr)$. This yields Lemma 5, $I(T_{j+1})\le(1+\varepsilon)(1-\gamma)I(T_j)+\theta$, and the branching-program size bound.
--
--   **Formalization Note**
--   1. The net condition is required in a slightly stronger form: $I(x)\le\max(\theta,(1+\varepsilon)I(q))$ for all $x,q$ in the same closed cell.
--   2. The source states the lemma for all $\theta>0$. For $\theta>e^{4\varepsilon/3}$ the right-hand side is less than $1$, while every grid has $w\ge1$, so the restriction $\theta\le1$ (the regime used in the source, where $\theta$ is a target index value) is necessary.
--   3. $I$ is a function on $\mathbb R$ with all hypotheses imposed on $[0,1]$.
-- source:
--   Mansour and McAllester, Boosting Using Branching Programs, COLT 2000, pp. 220-224, https://www.learningtheory.org/colt2000/papers/MansourMcAllester2.pdf, Section 3, Definition 3 and Lemma 4, p. 222 (theta restricted to (0,1]); journal version JCSS 64(1):103-112, 2002

import Mathlib

namespace FoundationsML.MultiClass

open Set

theorem branching_program_index_net_exists (I : ℝ → ℝ) (hcont : ContinuousOn I (Icc 0 1)) (hI0 : I 0 = 0) (hI1 : I 1 = 0)
    (hlow : ∀ q ∈ Icc (0 : ℝ) 1, min q (1 - q) ≤ I q) (hup : ∀ q ∈ Icc (0 : ℝ) 1, I q ≤ 1)
    (hmono : MonotoneOn I (Icc 0 (1 / 2))) (hanti : AntitoneOn I (Icc (1 / 2) 1))
    (θ ε : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ (w : ℕ) (u : ℕ → ℝ), u 0 = 0 ∧ u w = 1 ∧ (∀ i < w, u i < u (i + 1)) ∧
      (∀ i, 0 < i → i ≤ w → ∀ q ∈ Icc (u (i - 1)) (u i), ∀ x ∈ Icc (u (i - 1)) (u i),
        I x ≤ max θ ((1 + ε) * I q)) ∧
      (w : ℝ) ≤ 4 + 3 * Real.log (1 / θ) / ε := by sorry

end FoundationsML.MultiClass

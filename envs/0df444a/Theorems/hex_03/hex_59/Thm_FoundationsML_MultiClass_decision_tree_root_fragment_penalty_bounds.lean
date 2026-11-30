-- Prove2me | Theorems.hex_03.hex_59.Thm_FoundationsML_MultiClass_decision_tree_root_fragment_penalty_bounds
-- name    : FoundationsML.MultiClass.decision_tree_root_fragment_penalty_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:01:08.294708+00:00
-- url     : https://prove2.me/theorems/03596902-8293-56dd-907c-5fdd2920109a
-- title:
--   Jensen upper bound and reasonably-pruned lower bound $\frac{(\ln 2)|T|}{2|S|}\le f(T,S,R,\delta)$ for the root-fragment penalty (Mansour–McAllester, Section 3)
-- statement:
--   These are the second and third observations about the root-fragment penalty in Section 3 of Mansour and McAllester, *Generalization Bounds for Decision Trees* (COLT 2000).
--
--   Let $R$ be the set of leaves $L(R)$ of a root fragment of a decision tree $T$, and let $n=|S|>0$ be the sample size. For each leaf $v$:
--
--   1. $s_v=|S_v|>0$ is the number of sample points reaching $v$, and the leaves partition the sample, so $\sum_{v}s_v=n$;
--   2. $a_v=|A_v|\ge0$ is the encoding length of the path predicate of $v$;
--   3. $t_v=|T_v|\ge0$ is the encoding length of the subtree below $v$.
--
--   Let $L=\ln(2/\delta)\ge0$. The penalty of Theorem 3 is
--   $$
--   f=\sum_{v\in R}\frac{s_v}{n}\left(\sqrt{\frac{(\ln2)t_v}{2s_v}}+2\left(\sqrt{\frac{a_v}{s_v}}+\frac{a_v}{s_v}\right)+2\left(\sqrt{\frac{L}{s_v}}+\frac{L}{s_v}\right)\right).
--   $$
--   Let $|T|$ be any number.
--
--   1. **(Jensen upper bound)** If $\sum_{v}t_v\le|T|$, then
--   $$
--   f\le\sqrt{\frac{(\ln2)|T|}{2n}}+2\left(\sqrt{\frac{\sum_va_v}{n}}+\frac{\sum_va_v}{n}\right)+2\left(\sqrt{\frac{|L(R)|\,L}{n}}+\frac{|L(R)|\,L}{n}\right).
--   $$
--   2. **(Reasonably pruned lower bound)** If $(\ln2)t_v/(2s_v)\le1$ for every leaf $v$ and $|T|\le\sum_v(t_v+a_v)$, then
--   $$
--   \frac{(\ln2)|T|}{2n}\le f .
--   $$
--
--   The first bound shows that, for a small root fragment, the new penalty is close to the naive penalty $\sqrt{(\ln2)|T|/(2|S|)}$. The second shows that the new penalty never drops below $(\ln 2)|T|/(2|S|)$ on reasonably pruned trees.
--
--   **Formalization Note** The encoding lengths and sample counts are real numbers. The two encoding facts used by the source, $\sum_vt_v\le|T|$ and $|T|\le\sum_v(|T_v|+|A_v|)$, are taken as hypotheses.
-- source:
--   Mansour and McAllester, Generalization Bounds for Decision Trees, COLT 2000, pp. 69-74, https://www.learningtheory.org/colt2000/papers/MansourMcAllester.pdf, Section 3, the Jensen inequality display after Theorem 3 (p. 71) and the third observation for reasonably pruned trees (p. 71)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem decision_tree_root_fragment_penalty_bounds {ι : Type*} (R : Finset ι) (n L Ttot : ℝ) (hn : 0 < n) (hL : 0 ≤ L)
    (s a t : ι → ℝ) (hs : ∀ v ∈ R, 0 < s v) (ha : ∀ v ∈ R, 0 ≤ a v) (ht : ∀ v ∈ R, 0 ≤ t v)
    (hsum : ∑ v ∈ R, s v = n) :
    -- the bound `f(T,S,R,δ)` of Theorem 3, with `L = ln(2/δ)`
    let f : ℝ := ∑ v ∈ R, s v / n * (Real.sqrt (Real.log 2 * t v / (2 * s v)) +
      2 * (Real.sqrt (a v / s v) + a v / s v) + 2 * (Real.sqrt (L / s v) + L / s v))
    -- Jensen upper bound
    ((∑ v ∈ R, t v ≤ Ttot) →
      f ≤ Real.sqrt (Real.log 2 * Ttot / (2 * n)) +
        2 * (Real.sqrt ((∑ v ∈ R, a v) / n) + (∑ v ∈ R, a v) / n) +
        2 * (Real.sqrt (R.card * L / n) + R.card * L / n)) ∧
    -- lower bound for reasonably pruned trees
    ((∀ v ∈ R, Real.log 2 * t v / (2 * s v) ≤ 1) → Ttot ≤ ∑ v ∈ R, (t v + a v) →
      Real.log 2 * Ttot / (2 * n) ≤ f) := by sorry

end FoundationsML.MultiClass

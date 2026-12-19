-- Prove2me | Theorems.hex_34.hex_f9.Thm_ProperEqExtensive_Sec4_lemma_4_3_four_factor
-- name    : ProperEqExtensive.Sec4.lemma_4_3_four_factor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:55:58.073501+00:00
-- url     : https://prove2.me/theorems/34f90669-efaa-55a0-93e2-0349adf414c7
-- title:
--   Lemma 4.3(4): independent factors — the outside-subtree part of $s_\sigma$ equals that of $s_{p_j}$
-- statement:
--   Let $P$ and $Q$ be sets, $f:P\to(0,\infty)$ and $g:Q\to\mathbb R$. Suppose $g$ has a unique maximizer $b^\star\in Q$: $g(b)<g(b^\star)$ for all $b\in Q\setminus\{b^\star\}$. If $(a,b)\in P\times Q$ maximizes the product $f(a')\,g(b')$ over $P\times Q$, then
--
--   $$b=b^\star .$$
--
--   In particular, the $Q$-component of the optimizer is the same for every choice of $P$. This is the "independent optimization" step in the proof of Lemma 4.3, item 4. For $s\in S_{p_j}$, equation (5) factors as
--
--   $$\lambda(s)=\Bigl(\prod_{j'a'\succeq j,\ s[j'a']=1}\beta_{x^*}(a'|j')\Bigr)\Bigl(\prod_{j'a'\not\succeq j,\ s[j'a']=1}\beta_{x^*}(a'|j')\Bigr),$$
--
--   where the two terms depend on disjoint parts of $s$. Hence "at optimality, the values $s[\sigma']$ for sequences $\sigma'\not\succeq j$ ... are unaffected by whether the additional constraint $s[ja]=1$ exists". Taking $P$ to be the inside-subtree choices with or without the constraint shows $s_\sigma^{\not\succeq j}=s_{p_j}^{\not\succeq j}$.
--
--   **Formalization Note** The two factors are abstracted as $f$ (inside $j$'s subtree, positive because $\lambda$ has full support) and $g$ (outside it, unique optimum by the paper's no-ties convention).
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 4.3 item 4 and its proof (product of two independent terms), p. 11 (PDF p. 13).

import Mathlib

namespace ProperEqExtensive.Sec4

theorem lemma_4_3_four_factor {α β : Type} (P : Set α) (Q : Set β) (f : α → ℝ) (g : β → ℝ)
    (hf : ∀ a ∈ P, 0 < f a) (bstar : β) (hbstar : bstar ∈ Q)
    (huniq : ∀ b ∈ Q, b ≠ bstar → g b < g bstar) (a : α) (b : β) (ha : a ∈ P) (hb : b ∈ Q)
    (hmax : ∀ a' ∈ P, ∀ b' ∈ Q, f a' * g b' ≤ f a * g b) : b = bstar := by sorry

end ProperEqExtensive.Sec4

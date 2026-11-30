-- Prove2me | Theorems.hex_35.hex_95.Thm_FullHolant_Supplement_lemma_F_9_9_central_rm_contractions
-- name    : FullHolant.Supplement.lemma_F_9_9_central_rm_contractions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:32:15.347539+00:00
-- url     : https://prove2.me/theorems/35957b49-a486-5dbb-a574-cec5438b1566
-- title:
--   Every pair contraction of the central Reed–Muller restriction $R^{\mathrm{cen}}_8$ is the $X$-matching product on $\{t,\,t+p+q\}$
-- statement:
--   Index eight Boolean variables by the points $t \in \mathbb F_2^3$, and let $R^{\mathrm{cen}}_8$ be the central restriction of the Reed–Muller signature:
--   $$R^{\mathrm{cen}}_8(x) = \mathbf 1\Bigl[\,x = (a + u\cdot t)_{t \in \mathbb F_2^3} \text{ for some } a \in \mathbb F_2,\ 0 \neq u \in \mathbb F_2^3\Bigr].$$
--   For distinct $p, q \in \mathbb F_2^3$, put $h = p + q$. Contracting variables $p$ and $q$ through the edge $X$ keeps the strings with $x_p \neq x_q$ and leaves a signature on the six remaining variables.
--
--   **Claim.** For every assignment $y$ of the six remaining variables, the number of pairs $(a, u)$ with $u \neq 0$ whose codeword $c_{a,u}(t) = a + u\cdot t$ satisfies $c_{a,u}(p) \neq c_{a,u}(q)$ and agrees with $y$ off $\{p, q\}$ is
--   $$\#\{(a,u)\} = \begin{cases} 1, & \text{if } y_t \neq y_{t+h} \text{ for every } t \notin \{p, q\},\\ 0, & \text{otherwise.}\end{cases}$$
--   Equivalently,
--   $$\partial_{pq} R^{\mathrm{cen}}_8 = \bigotimes_{\{t,\, t+h\},\ t \notin \{p,q\}} X_{\{t,\,t+h\}},$$
--   an $X$-matching product on the translation matching $P_{pq} = \{\{t, t+h\}\}$ of Equation (F.41).
--
--   This is why $R^{\mathrm{cen}}_8$ is the arity-eight exception: it is not itself a matching product, yet it satisfies every contraction hypothesis of Lemmas F.9.9 and F.9.10. Its matchings are exactly the translation matchings, so a matching edge lies in $P_A \cap P_B$ for distinct $A, B$ only when $A \cap B = \emptyset$.
--
--   **Formalization Note.** Points of $\mathbb F_2^3$ are naturals $t < 8$ with coordinates `t.testBit 0, 1, 2`, so translation by $h$ is bitwise XOR. The assignment $y$ is a natural $< 256$ read through `testBit`. Each pair $(a, u)$ is encoded as one natural $< 16$ with $a$ its low bit and $u$ the rest. The finite statement is checked by kernel evaluation over all unordered pairs $p < q$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, discussion after Lemma F.9.9, Equation (F.44) ('The arity-eight exception is the central restriction of the Reed–Muller signature R^cen_8(x) = 1[x = (a + u·t)_{t∈F_2^3} for some a ∈ F_2, 0 ≠ u ∈ F_2^3]. This tensor has fourteen supported strings and is not a matching product, but each contraction is an X-matching product. For deleted variables p, q, the surviving pairs are {t, t+p+q}: each choice of one endpoint from every remaining pair has a unique extension with u·(p+q) = 1'), p.F-64 (PDF p.82).

import Mathlib.Data.Nat.Bitwise

namespace FullHolant.Supplement

theorem lemma_F_9_9_central_rm_contractions :
    ∀ q < 8, ∀ p < q, ∀ y < 256,
      ((List.range 16).filter (fun au =>
          decide (au / 2 ≠ 0) &&
          ((au % 2 == 1) ^^ ((au / 2).testBit 0 && p.testBit 0) ^^ ((au / 2).testBit 1 && p.testBit 1) ^^
              ((au / 2).testBit 2 && p.testBit 2)) !=
            ((au % 2 == 1) ^^ ((au / 2).testBit 0 && q.testBit 0) ^^ ((au / 2).testBit 1 && q.testBit 1) ^^
              ((au / 2).testBit 2 && q.testBit 2)) &&
          (List.range 8).all (fun t => t == p || t == q ||
            (((au % 2 == 1) ^^ ((au / 2).testBit 0 && t.testBit 0) ^^ ((au / 2).testBit 1 && t.testBit 1) ^^
              ((au / 2).testBit 2 && t.testBit 2)) == y.testBit t)))).length =
        if (List.range 8).all (fun t => t == p || t == q || y.testBit t != y.testBit (t ^^^ (p ^^^ q)))
        then 1 else 0 := by sorry

end FullHolant.Supplement

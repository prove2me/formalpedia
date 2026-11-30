-- Prove2me | Theorems.hex_0e.hex_3b.Thm_FourBlockIP_FPT_Supplement_normalization
-- name    : FourBlockIP.FPT.Supplement.normalization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:58:39.715261+00:00
-- url     : https://prove2.me/theorems/0e3b626c-715e-5821-9174-390f29e001f0
-- title:
--   Normalizing $q^-$, $q^+$, $\ell$ into $[0,|U|]$ does not change the answer of Max-Min Fair Matching (Koutecký–Lassota–Ligthart, proof of Theorem 13)
-- statement:
--   Let $I$ be an instance of Max-Min Fair Matching with size constraints, with bipartite graph $G=(U\,\dot\cup\,V,E)$, colouring $\operatorname{col}:U\to\mathcal C$, tolerance $\ell\in\mathbb Z_{\ge0}$ and size bounds $q^-,q^+\in\mathbb Z$. Let $I'$ be the same instance with the normalized parameters
--
--   $$q'^-=\max\{q^-,0\},\qquad q'^+=\min\{q^+,|U|\},\qquad \ell'=\min\{\ell,|U|\}.$$
--
--   Then $I'$ is a yes-instance if and only if $I$ is: a left-perfect many-to-one matching $M$ satisfies $\max_c|M(v)_c|-\min_c|M(v)_c|\le\ell$ and $q^-\le|M(v)|\le q^+$ for all $v$ exactly when it satisfies the same conditions with $\ell',q'^-,q'^+$.
--
--   This normalization bounds the box width of the integer program (15)–(17) by $\|u-l\|_\infty\le|U|$, which is what enters the running time of Theorem 2 in the proof of Theorem 13.
--
--   **Formalization Note** The instance is the published structure `FairMatchingInstance`; $I'$ is written as the structure update `{ I with qMinus := max I.qMinus 0, qPlus := min I.qPlus |U|, ell := min I.ell |U| }`.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), p. 21, proof of Theorem 13: 'All loads |M(v)| and color counts |M(v)_c| lie in {0, ..., |U|}, so we may replace q⁻ by max{q⁻, 0}, q⁺ by min{q⁺, |U|}, and ℓ by min{ℓ, |U|} without changing the answer.'

import Mathlib
import Definitions.hex_fa.hex_ac.Def_FourBlockIP_FPT_Supplement_FairMatching

namespace FourBlockIP.FPT.Supplement

theorem normalization (I : FairMatchingInstance) :
    ({ I with
        qMinus := max I.qMinus 0
        qPlus := min I.qPlus (I.nU : ℤ)
        ell := min I.ell I.nU } : FairMatchingInstance).IsYes ↔ I.IsYes := by sorry

end FourBlockIP.FPT.Supplement

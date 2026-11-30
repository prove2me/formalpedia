-- Prove2me | Theorems.hex_1c.hex_ca.Thm_GirthBethe_Sharp_ar_merge_inequality
-- name    : GirthBethe.Sharp.ar_merge_inequality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:13:23.737366+00:00
-- url     : https://prove2.me/theorems/1cca6ff5-66f9-5659-be0d-e39da23f99ed
-- title:
--   Anari–Rezaei Lemma 13: merging two adjacent coordinates does not decrease $\varphi$
-- statement:
--   For $p\in\Delta_n$ let $\varphi(p)=\sum_k p_k\log(p_1+\dots+p_k)+\sum_k p_k\log(p_k+\dots+p_n)-2\sum_k(1-p_k)\log(1-p_k)$. Let $(q,r,s,t)\in\Delta_4$ and suppose $r+s\le\gamma=(\sqrt{17}-3)/2$, equivalently $(r+s)^2+3(r+s)\le 2$. Then $\varphi(q,r,s,t)\le\varphi(q,r+s,t)$; explicitly,
--
--   $$r\log\Big(1-\frac{s}{q+r+s}\Big)+s\log\Big(1-\frac{r}{r+s+t}\Big)-2(1-r)\log(1-r)-2(1-s)\log(1-s)+2(1-r-s)\log(1-r-s)\le 0.$$
--
--   This is the reduction step that lets the bound $\varphi\le\log 2$ be proved by induction on the number of coordinates.
--
--   **Formalization Note** Lean's conventions $x/0=0$ and $\log 0=0$ are used; in the degenerate cases the corresponding terms carry the factor $r=0$ or $s=0$.
-- source:
--   Anari–Rezaei, A tight analysis of Bethe approximation for permanent, arXiv:1811.02933v2, p. 13, Lemma 13 (and the difference formula on p. 14)

import Mathlib

namespace GirthBethe.Sharp

/-- Anari–Rezaei, Lemma 13 (arXiv:1811.02933v2, p. 13): for `(q, r, s, t) ∈ Δ_4` with `r + s ≤ γ = (√17 - 3)/2` (equivalently `(r+s)^2 + 3(r+s) ≤ 2`), `φ(q, r, s, t) - φ(q, r + s, t) ≤ 0`, written out explicitly. -/
theorem ar_merge_inequality (q r s t : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hsum : q + r + s + t = 1) (hγ : (r + s) ^ 2 + 3 * (r + s) ≤ 2) :
    r * Real.log (1 - s / (q + r + s)) + s * Real.log (1 - r / (r + s + t)) -
        2 * ((1 - r) * Real.log (1 - r)) - 2 * ((1 - s) * Real.log (1 - s)) +
        2 * ((1 - r - s) * Real.log (1 - r - s)) ≤ 0 := by sorry

end GirthBethe.Sharp

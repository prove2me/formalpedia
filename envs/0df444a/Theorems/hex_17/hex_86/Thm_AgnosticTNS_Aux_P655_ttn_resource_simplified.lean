-- Prove2me | Theorems.hex_17.hex_86.Thm_AgnosticTNS_Aux_P655_ttn_resource_simplified
-- name    : AgnosticTNS.Aux.P655.ttn_resource_simplified
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:23:35.820605+00:00
-- url     : https://prove2.me/theorems/178633a2-8e23-549a-80e0-0dc62c1de83c
-- title:
--   $\chi^k d^{k(1+b\kappa)}\le(d\chi)^{k(b+1)}$ (Eq. 6.55)
-- statement:
--   This is Eq. (6.55) in the proof of Theorem 6.18 (tomography using a tree-cut decomposition).
--
--   Let $d\ge2$, $\chi\ge1$, and let $k,b\in\mathbb N$, where $k$ is the width of the tree-cut decomposition and $b=b_{\hat T}$ the maximum number of children in the rooted tree $\hat T$. Put $\kappa=\max\{1,\lceil\log_d\chi\rceil\}$. Then $d^\kappa\le d\chi$, and consequently
--
--   $$
--   \chi^k d^{\,k(1+b\kappa)}\ \le\ \chi^k d^k (d\chi)^{kb}\ =\ (d\chi)^{k(b+1)} .
--   $$
--
--   Combined with $b+1\le\max\{2,\Delta(\hat T)\}$ from (6.56), this turns the precise copy bound (6.49) into the simplified bound (6.50), $O\bigl(n^3\epsilon^{-4}((d\chi)^{k\max\{2,\Delta(\hat T)\}}+\log(n/\delta))\bigr)$.
--
--   **Formalization Note** $\lceil\log_d\chi\rceil$ is `Nat.clog d χ`, the least $q$ with $\chi\le d^q$.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Theorem 6.18, proof, Eqs. (6.48) and (6.55), pp.60–61

import Mathlib

namespace AgnosticTNS.Aux.P655

theorem ttn_resource_simplified (d χ k b : ℕ) (hd : 2 ≤ d) (hχ : 1 ≤ χ) :
    d ^ max 1 (Nat.clog d χ) ≤ d * χ ∧
      χ ^ k * d ^ (k * (1 + b * max 1 (Nat.clog d χ))) ≤ (d * χ) ^ (k * (b + 1)) := by sorry

end AgnosticTNS.Aux.P655

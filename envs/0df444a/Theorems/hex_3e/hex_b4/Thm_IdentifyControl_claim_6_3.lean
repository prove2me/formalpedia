-- Prove2me | Theorems.hex_3e.hex_b4.Thm_IdentifyControl_claim_6_3
-- name    : IdentifyControl.claim_6_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:56:44.369747+00:00
-- url     : https://prove2.me/theorems/3eb40356-3918-59c7-9690-3fe1da6e7c32
-- title:
--   Claim 6.3 — identifying sets for the set cover gadget
-- statement:
--   **Claim 6.3.** Let $U=\{0,\dots,n-1\}$ and let $T_0,\dots,T_{r-1}\subseteq U$ be sets such that every $u\in U$ lies in at least one of them. Let $k=\lceil\log_2 n\rceil$, $\ell=2^k$, and let $X$ be the set of vectors $x^{u,i}$ ($u\in U$, $i<\ell$) and $\bar x^h$ ($h<\ell$) built from this instance ([definition](p2m:definition/beb90343-4fc7-57f3-b59c-2d0cae2b2cd7)). Then a set $S\subseteq E$ of arcs is identifying for $X$ if and only if
--
--   1. $e'_j\in S$ for every $j\in\{0,\dots,k-1\}$, and
--   2. for every copy $i<\ell$, the sets selected in that copy cover $U$:
--   $$\bigcup_{T:\ e_{T,i}\in S} T = U.$$
--
--   Through this equivalence, a small identifying set for $X$ yields a small set cover in one of the $\ell$ copies. This is the step that transfers the hardness of approximating Set Cover to minimum identifying sets in Theorem 6.2.
--
--   **Formalization Note** The source writes $e'_i$ for $i\in\{0,\dots,\ell-1\}$ in condition 1; the arcs $e'$ are indexed by $j<k$. The covering hypothesis on the instance is implicit in the source. It is needed: an element $u$ lying in no set makes $x^{u,i}=\bar x^u$, so condition 2 would fail while $S$ could still be identifying.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, proof of Theorem 6.2, Claim 6.3, p. 18 (PDF 19)

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_be.hex_b9.Def_IdentifyControl_SetCoverX

set_option autoImplicit false

namespace IdentifyControl
open SCX

theorem claim_6_3 {n r : ℕ} (fam : Fin r → Finset (Fin n)) (hcov : ∀ u : Fin n, ∃ T, u ∈ fam T)
    (S : Finset (Arc n r)) :
    IsIdentifying (Xsc fam) S ↔
      (∀ j : Fin (kk n), Sum.inr j ∈ S) ∧
      ∀ i : Fin (ll n), ∀ u : Fin n, ∃ T, u ∈ fam T ∧ Sum.inl (T, i) ∈ S := by sorry

end IdentifyControl

-- Prove2me | Theorems.hex_03.hex_cc.Thm_MulticolourRamsey_large_total_spine_clique
-- name    : MulticolourRamsey.large_total_spine_clique
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T13:13:04.529629+00:00
-- url     : https://prove2.me/theorems/03cc2258-b2c6-5118-b569-da2af77d9064
-- title:
--   The large-total-spine case of the exponential Ramsey bound
-- statement:
--   Let an $r$-colouring of the complete graph on $n$ vertices have books with common reservoir $W$ and colour-$i$ spine $A_i$, each disjoint from $W$. Write $s=\sum_i |A_i|$. Suppose $r,k\ge2$, $0<\varepsilon<1$, $d\le\varepsilon^3/2$, $n\ge e^{-dk}r^{rk}$, $|W|\ge ((1+\varepsilon)/r)^s n$, and $s\ge \varepsilon^2 k$. There is a monochromatic clique on $k$ vertices. A book of colour $i$ requires each edge in $A_i\cup W$ that meets $A_i$ to have colour $i$.
-- source:
--   Balister, Bollobás, Campos, Griffiths, Hurley, Morris, Sahasrabudhe and Tiba, Upper bounds for multicolour Ramsey numbers, arXiv:2410.17197v2 §5, first case of the proof of Theorem 5.1. https://arxiv.org/html/2410.17197v2#S5. Reuses the argument verified for Lemma 5.3 in queelius submission cbec73a8-2e64-4692-8718-242a3c6e76d5.

import Mathlib
import Definitions.hex_5a.hex_cf.Def_AppliedComb_Ramsey_hypergraphRamseyNumber
open scoped BigOperators

namespace MulticolourRamsey

theorem large_total_spine_clique (n r k : ℕ) (hr : 2 ≤ r) (hk : 2 ≤ k)
    (ε d : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hd : d ≤ ε ^ 3 / 2)
    (χ : {S : Finset (Fin n) // S.card = 2} → Fin r) (A : Fin r → Finset (Fin n)) (W : Finset (Fin n))
    (hdisj : ∀ i, Disjoint (A i) W)
    (hbook : ∀ (i : Fin r) (S : Finset (Fin n)) (hS : S.card = 2),
      S ⊆ A i ∪ W → ¬ S ⊆ W → χ ⟨S, hS⟩ = i)
    (hn : Real.exp (-(d * (k : ℝ))) * (r : ℝ) ^ (r * k) ≤ (n : ℝ))
    (hsize : ((1 + ε) / (r : ℝ)) ^ (∑ i, (A i).card) * (n : ℝ) ≤ (W.card : ℝ))
    (hsum : ε ^ 2 * (k : ℝ) ≤ ∑ i, ((A i).card : ℝ)) :
    ∃ i : Fin r, ∃ H : Finset (Fin n), H.card = k ∧
      ∀ (S : Finset (Fin n)) (hS : S.card = 2), S ⊆ H → χ ⟨S, hS⟩ = i := by sorry
end MulticolourRamsey

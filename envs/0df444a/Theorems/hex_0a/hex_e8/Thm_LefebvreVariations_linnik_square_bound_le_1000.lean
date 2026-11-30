-- Prove2me | Theorems.hex_0a.hex_e8.Thm_LefebvreVariations_linnik_square_bound_le_1000
-- name    : LefebvreVariations.linnik_square_bound_le_1000
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:31:20.184519+00:00
-- url     : https://prove2.me/theorems/0ae8b045-eddc-428b-90a1-3eba56e1aff5
-- title:
--   Lefebvre's variations, No. 307 — on a theme by Linnik: the least prime in every arithmetic progression modulo q is at most q squared for q up to 1000
-- statement:
--   $$\forall q\in\{2,\dots,1000\},\ \forall a\ \text{with}\ \gcd(a,q)=1:\quad \exists\ p\ \text{prime},\ p\equiv a \pmod q,\ p\le q^{2}.$$
--
--   Linnik's theorem says the least prime $p(a,q)$ in an arithmetic progression $a \bmod q$ satisfies $p(a,q)\ll q^{L}$ for an absolute constant $L$; the best published exponent is $L\le 5$ (Xylouris, 2011, cited from memory), and the conjecture is that $q^{2}$ suffices (indeed $q^{1+\varepsilon}$ is expected). This is the conjectured bound $p\le q^{2}$ for all moduli up to $1000$, where it is a finite check. The worst ratio $p(a,q)/q^{2}$ over all $q\le 1000$ is $7/9$, attained at $q=3$.
--
--   **Formalization Note** The statement is the parent `linnik_conjecture` with the extra hypothesis `q ≤ 1000`; the congruence is `p % q = a % q`, so `a` may be larger than `q`. Since $\gcd(a,q)=1$ and $q>1$, $a\not\equiv 0$, so a prime in the class exists for each residue.
--
--   **Why this is a variation.** A variation of the open platform problem linnik_conjecture (Linnik constant L = 2: the least prime in every progression a mod q is at most q^2), kept in the parent's own formulation with the single added hypothesis q <= 1000, where the statement is a finite computation (checked in Python, worst ratio 7/9). It is the conjectured bound at small moduli, a partial result of the parent. No formal link to the general conjecture is claimed.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   Yu. V. Linnik, On the least prime in an arithmetic progression I, II, Mat. Sbornik 15 (1944) (cited from memory). Best exponent L <= 5: T. Xylouris, On Linnik's constant, Acta Arith. 150 (2011) (cited from memory; also named in the parent's own comment). The bound p <= q^2 for q <= 1000 is not quoted from a source: it was checked here by exhaustive computation in Python (every q from 2 to 1000, every a coprime to q; maximum of p(a,q)/q^2 is 7/9 at q=3).

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

theorem linnik_square_bound_le_1000 :
    ∀ q a : ℕ, 1 < q → q ≤ 1000 → Nat.Coprime a q →
      ∃ p : ℕ, Nat.Prime p ∧ p % q = a % q ∧ p ≤ q ^ 2 := by
  sorry

end LefebvreVariations

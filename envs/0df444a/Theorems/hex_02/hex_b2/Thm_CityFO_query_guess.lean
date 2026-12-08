-- Prove2me | Theorems.hex_02.hex_b2.Thm_CityFO_query_guess
-- name    : CityFO.query_guess
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:56.30159+00:00
-- url     : https://prove2.me/theorems/02b29a16-f637-5b79-b03d-62d2f5226248
-- title:
--   Guessing an independent secret
-- statement:
--   Let $A$ be an oracle adversary making at most $q$ queries on every path, and let its input $\mathrm{inp}(w)$ and oracle $O(w)$ depend only on $w\in W$ (finite). For any $f:Q\to M$ with $M$ finite, $$\Pr_{\omega,w,s\leftarrow M}[\exists\text{ query }y\text{ of }A^{O(w)}(\mathrm{inp}(w)):\ f(y)=s]\le q/|M|.$$
-- source:
--   Standard; used for the $H(s,\cdot)$ queries in the U^⊥̸ proof of D. Hofheinz, K. Hövelmanns, E. Kiltz, A modular analysis of the Fujisaki–Okamoto transformation, TCC 2017, https://eprint.iacr.org/2017/604

import Mathlib
import Definitions.hex_be.hex_b4.Def_CityFO

namespace CityFO

/-- **Guessing an independent secret.** An adversary making at most `q` queries (on every path),
whose oracle and input do not depend on a uniform secret `s ∈ M`, makes a query `y` with
`f y = s` with probability at most `q / |M|`. -/
theorem query_guess {I Q R α W M : Type} [Fintype W] [Fintype M] (A : OAdv I Q R α)
    (inp : W → I) (O : W → Q → R) (f : Q → M) (q : ℕ) (hA : A.Bounded (fun _ => true) q) :
    prob (fun x : A.Ω × W × M =>
      ∃ y ∈ (A.comp x.1 (inp x.2.1)).queries (O x.2.1), f y = x.2.2) ≤
      (q : ℝ) / Fintype.card M := by sorry
end CityFO

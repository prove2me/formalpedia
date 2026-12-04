-- Prove2me | Theorems.hex_33.hex_1b.Thm_StrictBoundedRuns_repeated_word_spacing_lattice
-- name    : StrictBoundedRuns.repeated_word_spacing_lattice
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T21:54:27.891859+00:00
-- url     : https://prove2.me/theorems/331b275b-161e-59ed-a855-78054c2a2d4b
-- title:
--   Exact affine spacing of two orbits sharing a successful word
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$; $\mathrm{step}(a,x)=(3^{t_a}x+c_a)/2^{b_a}$ with $(b,t,c)=(11,7,189)$ for $A$ and $(16,10,5103)$ for $B$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, and "$w$ is successful from $x$" from `collatzStrictBoundedRuns`; for a word $w$ let $K(w)=\sum_{a\in w}b_a$ (`wordClock`), $V(w)=\sum_{a\in w}t_a$ (`wordTernary`) and $N(a{:}w)=3^{V(w)}c_a+2^{b_a}N(w)$, $N([])=0$ (`wordNumerator`), so that $2^{K(w)}\,\mathrm{walk}(w,y)=3^{V(w)}y+N(w)$ whenever $w$ is successful from $y$.
--
--   **Theorem.** Let $u$ be successful from both $y$ and $y'$, and let $v$ be a prefix of $u$ ($u=v\mathbin{+\!\!+}s$). Then
--
--   $$2^{K(v)}\big(\mathrm{walk}(v,y)-\mathrm{walk}(v,y')\big)=3^{V(v)}\,(y-y'),\qquad 10\cdot 2^{K(u)-K(v)}\ \Big|\ \mathrm{walk}(v,y)-\mathrm{walk}(v,y').$$
--
--   So after every prefix the two images differ by a multiple of a lattice step $10\cdot 2^{K(u)-K(v)}$, and the spacing satisfies the exact affine relation.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR11.lean, sha256 745375b2144baaa62710f7efb11a0704fc368e08a9379325699e1bde9de8d854. Original formalization of this contribution; no external source. Theorem StrictBoundedRuns.repeated_word_spacing_lattice.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_92.hex_38.Def_collatzStrictBoundedRunsBinary

namespace StrictBoundedRuns

theorem repeated_word_spacing_lattice
    {u v : List Letter} {y y' : ℕ}
    (hy : Successful u y) (hy' : Successful u y')
    (hprefix : ∃ s : List Letter, u = v ++ s) :
    (2 : ℤ) ^ wordClock v *
        ((walk v y : ℤ) - (walk v y' : ℤ)) =
      (3 : ℤ) ^ wordTernary v * ((y : ℤ) - (y' : ℤ)) ∧
    ((10 * 2 ^ (wordClock u - wordClock v) : ℕ) : ℤ) ∣
      ((walk v y : ℤ) - (walk v y' : ℤ)) := by sorry

end StrictBoundedRuns

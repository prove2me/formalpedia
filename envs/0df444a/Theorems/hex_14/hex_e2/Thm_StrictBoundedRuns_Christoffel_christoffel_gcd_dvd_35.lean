-- Prove2me | Theorems.hex_14.hex_e2.Thm_StrictBoundedRuns_Christoffel_christoffel_gcd_dvd_35
-- name    : StrictBoundedRuns.Christoffel.christoffel_gcd_dvd_35
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-04T15:13:30.029462+00:00
-- url     : https://prove2.me/theorems/14e20079-9f68-5226-8b15-2fa58a70fe6c
-- title:
--   Christoffel words: the cycle numerator shares at most 35 with $2^K-3^P$
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$; $\mathrm{step}(a,x)=(3^{t_a}x+c_a)/2^{b_a}$ with $(b,t,c)=(11,7,189)$ for $A$ and $(16,10,5103)$ for $B$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, "$w$ is successful from $x$" (`Successful`), $K(w)=\sum_{a\in w}b_a$ (`wordClock`), $P(w)=\sum_{a\in w}t_a$ (`wordTernary`) and the integer numerator $N(w)$ with $2^{K(w)}\mathrm{walk}(w,x)=3^{P(w)}x+N(w)$ (`wordNumerator`).
--
--   **Theorem.** Let $u,v$ be coprime, $K=11u+16v$, $P=7u+10v$, and suppose $3^P<2^K$. For the lower Christoffel word $w$ of slope $u/(u+v)$ (`mechanicalWord u v`),
--
--   $$\gcd\big(2^K-3^P,\ N(w)\big)\ \Big|\ 35 .$$
--
--   A strict cycle with word $w$ requires $(2^K-3^P)\,x=N(w)$ for a positive integer $x$. Hence no Christoffel word of a coprime slope with $2^K-3^P>35$ is the word of a strict cycle: for every coprime slope, the most balanced word is excluded outright.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR13.lean, sha256 b4bdb7f25ab03fcb29f84a27650254ef03dd0a77548aee8e5eaf1b75ceb7ab97. Original formalization of this contribution; no external source. Theorem christoffel_gcd_dvd_35.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_c6.hex_5e.Def_collatzStrictBoundedRunsFactors

namespace StrictBoundedRuns.Christoffel

theorem christoffel_gcd_dvd_35 (u v : ℕ)
    (hc : Nat.Coprime u v)
    (hlt : (3 : ℕ) ^ (7 * u + 10 * v) < 2 ^ (11 * u + 16 * v)) :
    Nat.gcd (2 ^ (11 * u + 16 * v) - 3 ^ (7 * u + 10 * v))
      (wordNumerator (mechanicalWord u v)) ∣ 35 := by sorry

end StrictBoundedRuns.Christoffel

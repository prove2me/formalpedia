-- Prove2me | Theorems.hex_0d.hex_01.Thm_StrictBoundedRuns_Christoffel_phaseClock_relations
-- name    : StrictBoundedRuns.Christoffel.phaseClock_relations
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-04T16:08:04.081995+00:00
-- url     : https://prove2.me/theorems/0d0103aa-440e-50c4-bb57-05a38936f495
-- title:
--   The two inverse slopes are powers of one phase unit modulo 2^K - 3^P
-- statement:
--   Use the guarded maps $A,B$ of the strict Collatz subsystem: $A(x)=(3^7x+189)/2^{11}$ and $B(x)=(3^{10}x+5103)/2^{16}$. A word $w$ over $\{A,B\}$ has binary clock $K(w)=\sum b_a$ (`wordClock`, $b_A=11$, $b_B=16$), ternary clock $P(w)=\sum t_a$ (`wordTernary`, $t_A=7$, $t_B=10$) and integer numerator $N(w)$ (`wordNumerator`) with $2^{K(w)}\,w(x)=3^{P(w)}x+N(w)$; `cycleDenominator w` $=2^{K(w)}-3^{P(w)}$. A strict cycle with word $w$ is a positive integer $x$ with $(2^{K}-3^{P})x=N(w)$. For coprime $u,v$, `mechanicalWord u v` is the lower Christoffel word with $u$ letters $A$ and $v$ letters $B$.
--
--   **Theorem.** Let $u,v$ be coprime naturals, $K=11u+16v$, $P=7u+10v$, $D=2^K-3^P$, and suppose $3^P<2^K$. Let $a,b$ be naturals with $ub=va+1$, and in $\mathbb Z/D\mathbb Z$ put $X=2^{11}3^{-7}$, $Y=2^{16}3^{-10}$, $T=X^aY^b$. Then
--
--   $$X\,T^{v}=1,\qquad Y=T^{u}.$$
--
--   So modulo the cycle denominator every prefix product $X^{A}Y^{B}$ of a word with these counts is a single power of $T$, which turns the cycle condition into a polynomial identity in one unit.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR14.lean, sha256 edb2bcb3ea8b04ca91d3e0ee26e83e676a8ee601fbed49353b1a4b7a2e3aada3. Original formalization of this contribution; no external source. Theorem phaseClock_relations.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_ff.hex_91.Def_collatzStrictBoundedRunsPhase

namespace StrictBoundedRuns.Christoffel

theorem phaseClock_relations (u v a b : ℕ) (hc : Nat.Coprime u v)
    (hlt : (3 : ℕ) ^ (7 * u + 10 * v) < 2 ^ (11 * u + 16 * v))
    (hab : u * b = v * a + 1) :
    phaseClockX (phaseClockD u v) * phaseClockT (phaseClockD u v) a b ^ v = 1 ∧
      phaseClockY (phaseClockD u v) = phaseClockT (phaseClockD u v) a b ^ u := by sorry

end StrictBoundedRuns.Christoffel

-- Prove2me | Theorems.hex_0d.hex_ef.Thm_StrictBoundedRuns_Christoffel_phaseClock_sub_one_unit
-- name    : StrictBoundedRuns.Christoffel.phaseClock_sub_one_unit
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-04T16:08:19.421114+00:00
-- url     : https://prove2.me/theorems/0deff13c-0dc7-5c2e-823c-14a1ec7aa347
-- title:
--   T - 1 is a unit modulo 2^K - 3^P
-- statement:
--   Use the guarded maps $A,B$ of the strict Collatz subsystem: $A(x)=(3^7x+189)/2^{11}$ and $B(x)=(3^{10}x+5103)/2^{16}$. A word $w$ over $\{A,B\}$ has binary clock $K(w)=\sum b_a$ (`wordClock`, $b_A=11$, $b_B=16$), ternary clock $P(w)=\sum t_a$ (`wordTernary`, $t_A=7$, $t_B=10$) and integer numerator $N(w)$ (`wordNumerator`) with $2^{K(w)}\,w(x)=3^{P(w)}x+N(w)$; `cycleDenominator w` $=2^{K(w)}-3^{P(w)}$. A strict cycle with word $w$ is a positive integer $x$ with $(2^{K}-3^{P})x=N(w)$. For coprime $u,v$, `mechanicalWord u v` is the lower Christoffel word with $u$ letters $A$ and $v$ letters $B$.
--
--   **Theorem.** Let $u,v$ be coprime naturals, $K=11u+16v$, $P=7u+10v$, $D=2^K-3^P$, and suppose $3^P<2^K$. With $a,b,T$ as above ($ub=va+1$), $T-1$ is a unit of $\mathbb Z/D\mathbb Z$.
--
--   Geometric sums $1+T+\dots+T^{n-1}=(T^n-1)/(T-1)$ can therefore be evaluated modulo $D$; this is what makes the Christoffel numerator computable in closed form modulo $D$.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR14.lean, sha256 edb2bcb3ea8b04ca91d3e0ee26e83e676a8ee601fbed49353b1a4b7a2e3aada3. Original formalization of this contribution; no external source. Theorem phaseClock_sub_one_unit.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_ff.hex_91.Def_collatzStrictBoundedRunsPhase

namespace StrictBoundedRuns.Christoffel

theorem phaseClock_sub_one_unit (u v a b : ℕ) (hc : Nat.Coprime u v)
    (hlt : (3 : ℕ) ^ (7 * u + 10 * v) < 2 ^ (11 * u + 16 * v))
    (hab : u * b = v * a + 1) :
    IsUnit (phaseClockT (phaseClockD u v) a b - 1) := by sorry

end StrictBoundedRuns.Christoffel

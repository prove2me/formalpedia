-- Prove2me | Theorems.hex_01.hex_71.Thm_Renneson_FormalCuts_Four_certified
-- name    : Renneson.FormalCuts.Four.certified
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:21:47.64989+00:00
-- url     : https://prove2.me/theorems/01716c7b-f210-526d-a76b-10ed75d18764
-- title:
--   Subdivision certificate for the polynomial sign (G5)
-- statement:
--   This is a finite certificate about one explicit table of integers and one explicit subdivision tree.
--
--   **Coefficient tables.** A table $p=(p_{ijkl})$ is an integer array indexed by $0\le i\le5$, $0\le j\le4$, $0\le k\le3$, $0\le l\le3$ ($480$ entries; the type `Net` of nested tuples). It encodes the polynomial
--   $$P_p(x,y,a,v)=\sum_{i,j,k,l}p_{ijkl}\,x^i(1-x)^{5-i}\,y^j(1-y)^{4-j}\,a^k(1-a)^{3-k}\,v^l(1-v)^{3-l},$$
--   a Bernstein-type expansion without binomial factors, of degrees $(5,4,3,3)$ in $(x,y,a,v)$.
--
--   **Halving.** For a coordinate of degree $d$, the left and right halving maps (`half3`, `half4`, `half5`) send a coefficient line $(q_0,\dots,q_d)$ to
--   $$q^{\mathrm L}_i=2^{d-i}\sum_{j\le i}\binom{d-j}{i-j}q_j,\qquad q^{\mathrm R}_i=2^{i}\sum_{j\ge i}\binom{j}{i}q_j .$$
--   These are the coefficient lines of $2^d f(z/2)$ and $2^d f((1+z)/2)$ for $f(z)=\sum_i q_i z^i(1-z)^{d-i}$, i.e. of the two halves of $[0,1]$ rescaled to the unit interval. Halving a table in one coordinate applies the map to every line in that direction.
--
--   **Check.** A subdivision tree (`Tree`) is a finite binary tree whose internal nodes carry a coordinate label $r\in\{0,1,2,3\}$, standing for $x,y,a,v$ respectively. The Boolean check `verify` of a tree $T$ on a table $p$ is defined recursively: at a leaf it succeeds iff all $480$ entries of $p$ are $\ge 0$; at a node labelled $r$ with subtrees $T_{\mathrm L},T_{\mathrm R}$ it succeeds iff $T_{\mathrm L}$ succeeds on the left half of $p$ in coordinate $r$ and $T_{\mathrm R}$ succeeds on the right half.
--
--   **Statement.** For the explicit table $p^\star$ (`poly`) and the explicit tree $T^\star$ (`witness`) written out in the source file,
--   $$\operatorname{verify}(T^\star,p^\star)=\mathrm{true}:$$
--   for every leaf $\lambda$ of $T^\star$, every entry of the table obtained from $p^\star$ by the halvings along the path from the root to $\lambda$ is nonnegative. The tree $T^\star$ has $276$ leaves and depth $23$, matching the $276$ boxes at maximum depth $23$ reported in Section 8.4. The proof is an exhaustive exact integer computation carried out by the Lean kernel.
--
--   **Meaning (proved separately, not part of this statement).** The development shows that $P_{p^\star}(x,y,a,v)=10000\,G_5\big(x,y,2a-1,(1-v)/2\big)$, where
--   $$G_5(x,y,u,t)=(1-t)^2+\big(\tfrac1{50}+(1+u)x\big)\Big((1-t)\big(\mu t+wu^2-c+2(1-2t)Q\big)-20(1-2t)tu^2\Big)$$
--   is the left side of (G5) with $v=1-2t$, $\mu=9.68$, $w=5.7$, $c=4.61$ and $Q=Q(x,y,u,t)$ as in Section 8.3. Since the basis products are nonnegative on the unit cube, the certificate yields $G_5(x,y,u,t)\ge0$ for $x,y\in[0,1]$, $u\in[-1,1]$, $t\in[0,1/2]$. Only nonnegativity of the leaf coefficients is checked (the paper's checker reports strictly positive ones); this non-strict form is what the formal proof uses.
--
--   Role: this is the (G5) half of the sign verification of Section 8.4; the two-variable inequality (G4) has its own certificate. The resulting sign of (G5) enters the proof of Lemma 8.1, the reciprocal-degree bound for bipartite graphs, which Section 8.5 averages over all complementary cuts to prove Theorem 2.1 for $n\ge100$.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalCuts.Four.certified` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalCuts/SignFour.lean#L1465-L1466

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02

namespace Renneson

namespace FormalCuts.Four

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option linter.unnecessarySeqFocus false

set_option maxHeartbeats 100000000 in
theorem certified : verify witness poly = true := by sorry
end FormalCuts.Four

end Renneson

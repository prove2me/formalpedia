-- Prove2me | Theorems.hex_23.hex_1d.Thm_ContiguousCake597_Approximate_encInput_injective
-- name    : ContiguousCake597.Approximate.encInput_injective
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:25:38.7551+00:00
-- url     : https://prove2.me/theorems/231d6c7f-3886-4521-8b09-4e38566a6015
-- title:
--   Injectivity of the cake-instance encoding
-- statement:
--   The binary code of a cake-cutting instance determines the instance.
--
--   Let $D$ and $D'$ be finite step-density cake data (a number $n$ of agents and, for each agent, a list of rational knots and a list of rational density levels), let $p,q,p',q'$ be natural numbers, and let $m$ be a precision mode (exact, binary or unary). If the input strings agree,
--   $$\mathrm{enc}_m(D,p,q)=\mathrm{enc}_m(D',p',q'),$$
--   then $D=D'$, and, unless $m$ is the exact mode (whose code omits the precision), also $p=p'$ and $q=q'$.
--
--   This holds because every component of the code (self-delimiting binary numbers, length-prefixed rational lists, rationals written as reduced numerator and denominator, unary numbers terminated by $0$) is prefix-free. It is used to recover the instance underlying any answer of the search problems $\mathcal C_{m,r}$, so that answers of a target instance can be read as answers for the source instance.
--
--   **Formalization Note** The statement is about `encInput` of §2.1 (the encoding fixed by the mission definitions); the exact mode ignores $p,q$, hence the guard.
-- source:
--   Kawase, Roy, Sanpui, PPAD-Completeness of Contiguous Envy-Free Cake Cutting with Additive Valuations, STOC 2027 submission #597 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/597.pdf, §2.1, printed pp.3–4 (input encoding of the Contiguous-EF problem)

import Definitions.hex_5d.hex_35.Def_ContiguousCake597_Approximate_Search

namespace ContiguousCake597.Approximate

theorem encInput_injective (mode : Precision) (D D' : CakeData) (p q p' q' : ℕ)
    (h : encInput mode D p q = encInput mode D' p' q') :
    D = D' ∧ (mode ≠ .exact → p = p' ∧ q = q') := by sorry

end ContiguousCake597.Approximate

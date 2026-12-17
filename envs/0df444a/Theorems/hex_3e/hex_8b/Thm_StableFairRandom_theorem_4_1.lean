-- Prove2me | Theorems.hex_3e.hex_8b.Thm_StableFairRandom_theorem_4_1
-- name    : StableFairRandom.theorem_4_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:37:07.294727+00:00
-- url     : https://prove2.me/theorems/3e8bfe94-0b8e-575f-91e4-332a1da70ee8
-- title:
--   Theorem 4.1 — deterministic choices agree on the box iff fractional choices agree
-- statement:
--   Let $q\in\mathbb Z_{++}$ and let $v,u:\mathbb Z^E\to\mathbb R\cup\{-\infty\}$ be normalized M♮-concave functions with $\mathrm{dom}(v),\mathrm{dom}(u)\subseteq\{0,1,\dots,q\}^E$. Then $\mathcal C_v(s)=\mathcal C_u(s)$ for every $s\in\{0,1,\dots,q\}^E$ if and only if $\bar C_v(x)=\bar C_u(x)$ for every $x\in\mathbb R^E_+$, where $\mathcal C_h(s)=\arg\max\{h(t):0\le t\le s, t\in\mathbb Z^E\}$ and $\bar C_h(x)=\arg\max\{\bar h(z):0\le z\le x\}$.
--
--   Differences from the source:
--   - encoding: concave closure $\bar v(z)=\max\{E_\mu[v(X)] : \mu\in\Delta(\mathrm{dom}\,v), E_\mu[X]=z\}$, $-\infty$ if no lottery (eq. (1)) → `ConstrainedTrading.concaveExt v z`, an `EReal` supremum over finite convex representations of $z$ by integer points; reason: dom $v$ is finite, so the supremum is attained and equals the maximum; both are $-\infty$ off conv dom $v$
-- source:
--   Imamura and Kawase, Stable and Fair Random Allocations in a Two-Sided Discrete-Concave Market, arXiv:2606.18574v2, Theorem 4.1, p. 16

import Mathlib
import Definitions.hex_28.hex_18.Def_ConstrainedTrading_MNatConcave
import Definitions.hex_01.hex_95.Def_StableFairRandom_Choice

namespace StableFairRandom

open ConstrainedTrading

/-- **Theorem 4.1** (Imamura and Kawase, arXiv:2606.18574v2, Theorem 4.1, p. 16). Let
`v, u : ℤ^E → ℝ ∪ {−∞}` be normalized M♮-concave functions with
`dom(v), dom(u) ⊆ {0,1,…,q}^E`. Then `𝒞_v(s) = 𝒞_u(s)` for every `s ∈ {0,1,…,q}^E` if and only
if `C̄_v(x) = C̄_u(x)` for every `x ∈ ℝ^E_+`.

**Formalization Note.** `𝒞_h(s) = argmax {h(t) : 0 ≤ t ≤ s, t ∈ ℤ^E}` is `detChoice h s` and
`C̄_h(x) = argmax {h̄(z) : 0 ≤ z ≤ x}` is `fracChoice h x` (p. 15); normalized is `h(0) = 0`;
`q` is a positive integer (Appendix B, p. 29). -/
theorem theorem_4_1 {E : Type*} [Fintype E] [DecidableEq E] (q : ℕ) (hq : 0 < q)
    (v u : (E → ℤ) → WithBot ℝ) (hv0 : v 0 = 0) (hu0 : u 0 = 0)
    (hv : MNatConcave v) (hu : MNatConcave u) (hvQ : DomInBox q v) (huQ : DomInBox q u) :
    (∀ s, InBox q s → detChoice v s = detChoice u s) ↔
      (∀ x : E → ℝ, 0 ≤ x → fracChoice v x = fracChoice u x) := by sorry

end StableFairRandom

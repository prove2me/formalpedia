-- Prove2me | Theorems.hex_40.hex_5a.Thm_PPADSIS_SubexpSIS_Pebble_bennett_line
-- name    : PPADSIS.SubexpSIS.Pebble.bennett_line
-- status  : Proved
-- author  : @arka
-- created : 2026-11-30T22:36:46.634654+00:00
-- url     : https://prove2.me/theorems/405ac60e-dd90-55fc-9e4c-55f08ee5e431
-- title:
--   Theorem 3.3 (combinatorial core) — the Bennett line decodes every EOML solution into an RSVL solution
-- statement:
--   **The Bennett line reduces End-of-Metered-Line solutions to RSVL solutions** (combinatorial core of Theorem 3.3). Let $S:X\to X$, $V:X\times\mathbb N\to\{0,1\}$, $v_0\in X$ and $L\in\mathbb N$ satisfy the RSVL promise
--   $$V(S^i(v_0),i)=1\qquad\text{for all } i\le L .$$
--   Then the metered line $\mathcal B=$ `bennett S V v0 L` (definition `PPADSIS_SubexpSIS_Pebbling`: Bennett's reversible pebbling of $[0,L]$, vertices = step counter plus pebbles) satisfies:
--   1. **Guarantee.** $P(y_0)=y_0\ne S(y_0)$ and $M(y_0)=1$ for its source $y_0$.
--   2. **Decoding.** Every End-of-Metered-Line solution $y$ of $\mathcal B$ (end of line, false source, or miscount, at any vertex) is a valid vertex storing at most $2\lfloor\log_2 L\rfloor+3$ pebbles, one of which is an RSVL solution: a pebble $(v,i)$ with $i\le L$ and $V(v,i)=1$ that is a sink ($i=L$) or a false positive ($v\ne S^i(v_0)$).
--   3. **Length.** The line has at most $3L^2+1$ steps.
--
--   This is the reduction behind the paragraph after Theorem 3.3 (p. 21): every non-self-loop vertex, in particular every solution, stores $O(\log L)$ accepted pairs, so a decoder that picks one at random finds an RSVL solution with probability $\Omega(1/\log L)$. The paper states $\lceil\log L\rceil+1$ pairs; this schedule (Bennett's, for arbitrary $L$ via its binary expansion) gives $2\lfloor\log_2 L\rfloor+3$, which suffices for the $|I|^{-O(1)}$ success probability of Theorem 3.3.
-- source:
--   Arka Rai Choudhuri, PPAD Hardness from SIS, STOC 2027 submission (manuscript), Theorem 3.3 and the paragraph after it, p. 21; Definitions 3.1–3.2, pp. 20–21

import Mathlib
import Definitions.hex_26.hex_7d.Def_PPADSIS_SubexpSIS_Pebbling

namespace PPADSIS.SubexpSIS.Pebble

theorem bennett_line {X : Type} (S : X → X) (V : X → ℕ → Bool) (v0 : X) (L : ℕ)
    (hp : ∀ i ≤ L, V (S^[i] v0) i = true) :
    ((bennett S V v0 L).pred (bennett S V v0 L).y0 = (bennett S V v0 L).y0 ∧
      (bennett S V v0 L).y0 ≠ (bennett S V v0 L).succ (bennett S V v0 L).y0 ∧
      (bennett S V v0 L).meter (bennett S V v0 L).y0 = 1) ∧
    (∀ y, (bennett S V v0 L).IsSol y →
      (bennett S V v0 L).Valid y ∧ y.2.length ≤ 2 * Nat.log 2 L + 3 ∧
      ∃ p ∈ y.2, V p.1 p.2 = true ∧ p.2 ≤ L ∧ (p.2 = L ∨ p.1 ≠ S^[p.2] v0)) ∧
    (bennett S V v0 L).T ≤ 3 * L ^ 2 + 1 := by sorry

end PPADSIS.SubexpSIS.Pebble

-- Prove2me | Theorems.hex_08.hex_9f.Thm_ProperEqExtensive_Sec3_partX_conv_repr
-- name    : ProperEqExtensive.Sec3.partX_conv_repr
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:10:43.122359+00:00
-- url     : https://prove2.me/theorems/089f8d77-7c72-515a-b9b2-61e93c40682e
-- title:
--   Partition polytope: $X=\operatorname{conv}(\{\bot\}\cup(\{0\}\times Z))$
-- statement:
--   In the Partition construction of Theorem 3.3, let $w\in\mathbb Z^d$ and
--
--   $$X=\{(t,z)\in[0,1]\times\mathbb R^d:\ \|z\|_\infty\le1-t,\ \langle w,z\rangle\le1-t\},\qquad Z=\{z\in[-1,1]^d:\ \langle w,z\rangle\le1\}.$$
--
--   Then a point $v\in\mathbb R^{1+d}$ lies in $X$ if and only if there are $t\in[0,1]$ and $z'\in Z$ with
--
--   $$v=t\cdot\bot+(1-t)\cdot(0,z'),\qquad \bot=(1,0).$$
--
--   This is the identity
--
--   $$X=\operatorname{conv}\bigl(\{(1,0)\}\cup(\{0\}\times Z)\bigr)$$
--
--   stated in the proof of Theorem 3.3. Since $Z$ is convex, the convex hull of $\{\bot\}\cup(\{0\}\times Z)$ consists exactly of the segments from $\bot$ to points of $\{0\}\times Z$. It describes $X$ as a cone-like polytope with apex $\bot$ over the base $Z$. The vertices of $X$ are therefore $\bot$ together with $(0,z)$ for the vertices $z$ of $Z$, which is the classification of P1's pure strategies used in Lemmas 3.4–3.6.
--
--   **Formalization Note** Points are `Fin (d+1) → ℝ` with coordinate $0$ equal to $t$. $\bot$ is `Pi.single 0 1` and $(0,z')$ is `Fin.cons 0 z'`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Theorem 3.3, definition of X (second description X = conv({(1,0)} ∪ ({0} × Z))), p. 8 (PDF p. 10).

import Mathlib
import Definitions.hex_c3.hex_60.Def_ProperEqExtensive_Poly

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

theorem partX_conv_repr {d : ℕ} (w : Fin d → ℤ) (v : Fin (d + 1) → ℝ) :
    v ∈ partX w ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∃ z : Fin d → ℝ, (∀ i, |z i| ≤ 1) ∧
      ∑ i, (w i : ℝ) * z i ≤ 1 ∧ v = t • Pi.single 0 1 + (1 - t) • Fin.cons 0 z := by sorry

end ProperEqExtensive.Sec3

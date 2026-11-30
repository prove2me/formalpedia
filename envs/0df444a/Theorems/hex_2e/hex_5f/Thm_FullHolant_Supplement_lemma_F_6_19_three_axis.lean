-- Prove2me | Theorems.hex_2e.hex_5f.Thm_FullHolant_Supplement_lemma_F_6_19_three_axis
-- name    : FullHolant.Supplement.lemma_F_6_19_three_axis
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:40:26.522133+00:00
-- url     : https://prove2.me/theorems/2e5f2086-c6a5-4db8-a5ab-1db0aa830b2b
-- title:
--   Theorem F.6.19, (2+2+2) case — vanishing determinant pencils force a three-binary product $c_{uvw} = c\,r_1^u r_2^v r_3^w$
-- statement:
--   This lemma isolates the algebraic core of the $(2+2+2)$ case in the proof of Theorem F.6.19 (arity-six factorization from contractions).
--
--   1. **Determinant pencil.** Let $a,b,c,d,e,f,g,h \in \mathbb C$, and suppose the quadratic
--   $$p(s) = \det\begin{pmatrix} a - s e & b - s f \\ c - s g & d - s h \end{pmatrix}$$
--   vanishes at three distinct points $s_1, s_2, s_3$. Then both faces have rank one:
--   $$ad - bc = 0 \qquad\text{and}\qquad eh - fg = 0.$$
--   2. **Three-axis factorization.** Let $(c_{uvw})_{u,v,w \in \{0,1\}}$ be eight nonzero complex numbers. Suppose every axis face minor vanishes, that is, for every value of the fixed coordinate,
--   $$c_{00w}c_{11w} = c_{01w}c_{10w}, \qquad c_{0v0}c_{1v1} = c_{0v1}c_{1v0}, \qquad c_{u00}c_{u11} = c_{u01}c_{u10}.$$
--   Then there are $r_1, r_2, r_3 \in \mathbb C$ with
--   $$c_{uvw} = c_{000}\, r_1^{u} r_2^{v} r_3^{w} \qquad \text{for all } u, v, w.$$
--
--   In the theorem, closing one binary block of a $(2+2+2)$ support at phase $s \in \mu_N$ (with $N \ge 3$) produces the pencil of item 1, whose determinant vanishes at every phase. Item 1 therefore gives the rank-one conditions on the two faces orthogonal to that axis, and item 2 combines the three axes into the required product of three nonsingular binaries.
--
--   **Formalization Note.** Bits are elements of `Fin 2`, and the exponent $u$ is `u.val`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Theorem F.6.19, (2+2+2) case ('det(c_{uv0} − s c_{uv1})_{u,v} = 0. This polynomial has degree at most two and at least three roots. Its constant and quadratic coefficients show that the two faces obtained by fixing that coordinate have rank one. Doing this for all three axes makes every axis face minor zero. Since all eight entries are nonzero, the ratios along each axis are independent of the other two bits, so c_{uvw} = c r_1^u r_2^v r_3^w.'), p.F-43 (PDF p.61).

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

namespace FullHolant.Supplement

theorem lemma_F_6_19_three_axis :
    (∀ a b c d e f g h s₁ s₂ s₃ : ℂ, s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ →
      (a - s₁ * e) * (d - s₁ * h) - (b - s₁ * f) * (c - s₁ * g) = 0 →
      (a - s₂ * e) * (d - s₂ * h) - (b - s₂ * f) * (c - s₂ * g) = 0 →
      (a - s₃ * e) * (d - s₃ * h) - (b - s₃ * f) * (c - s₃ * g) = 0 →
      a * d - b * c = 0 ∧ e * h - f * g = 0) ∧
    (∀ C : Fin 2 → Fin 2 → Fin 2 → ℂ, (∀ u v w, C u v w ≠ 0) →
      (∀ w, C 0 0 w * C 1 1 w = C 0 1 w * C 1 0 w) →
      (∀ v, C 0 v 0 * C 1 v 1 = C 0 v 1 * C 1 v 0) →
      (∀ u, C u 0 0 * C u 1 1 = C u 0 1 * C u 1 0) →
      ∃ r₁ r₂ r₃ : ℂ, ∀ u v w : Fin 2,
        C u v w = C 0 0 0 * r₁ ^ u.val * r₂ ^ v.val * r₃ ^ w.val) := by sorry

end FullHolant.Supplement

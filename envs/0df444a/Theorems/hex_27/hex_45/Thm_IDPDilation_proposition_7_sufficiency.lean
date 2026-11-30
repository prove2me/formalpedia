-- Prove2me | Theorems.hex_27.hex_45.Thm_IDPDilation_proposition_7_sufficiency
-- name    : IDPDilation.proposition_7_sufficiency
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:22:43.934207+00:00
-- url     : https://prove2.me/theorems/2745004c-3883-58b4-842f-aa069ce683de
-- title:
--   Proposition 7 of [Lig26], sufficiency: the IDP after an $M$-dilation makes every value function convex extensible along every line
-- statement:
--   Let $\mathcal A$ be a class of integer matrices that is closed under inverting columns and has the IDP after an $M$-dilation, $M\ge1$. Then for every $A\in\mathcal A\cap\mathbb Z^{m\times n}$, every separable convex $f:\mathbb R^n\to\mathbb R\cup\{\infty\}$, every $r\in\mathbb Z^m$ and every line $L\subseteq\mathbb R^m$, the value function
--
--   $$h(z)=\inf\{f(x): Ax=r+Mz,\ x\in\mathbb Z^n\}$$
--
--   is convex extensible on $L\cap\mathbb Z^m$.
--
--   Together with `IDPDilation.proposition_7_necessity` this gives the equivalence of Proposition 7 of [Lig26]. It is the bridge from the IDP after dilation (Lemma 8, Corollaries 12, 13, 15) to periodic convexity of value functions along lines, as used for instance in Theorem 20.
--
--   **Formalization Note** $h$ is `FourBlockIP.FPT.valueFn` (an `EReal` infimum, so $-\infty$ is allowed) and convex extensibility is `ConvexExtensibleOnExt`.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Section 2, pp. 7-8, Proposition 7: 'Then A has the IDP after an M-dilation if and only if the value function h : Z^m → R ∪ {∞} given by h(z) = min{f(x) | Ax = r + Mz, x ∈ Z^n} is convex extensible on any line for any separable convex f : R^n → R ∪ {∞} and offset vector r ∈ Z^m', 'if' part of the proof.

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

namespace IDPDilation

open FourBlockIP.FPT

theorem proposition_7_sufficiency (cls : MatrixClass) (M : ℕ) (hM : 0 < M)
    (hIDP : IDPAfterDilation cls M) (hcls : ClosedUnderInvertingColumns cls) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls)
    (f : SepConvexExt n) (r : Fin m → ℤ) (L : AffineSubspace ℝ (Fin m → ℝ))
    (hL : Module.finrank ℝ L.direction = 1) :
    ConvexExtensibleOnExt (valueFn A f r M) {z | castVec z ∈ L} := by sorry

end IDPDilation

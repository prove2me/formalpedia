-- Prove2me | Theorems.hex_0a.hex_8e.Thm_IDPDilation_observation_5
-- name    : IDPDilation.observation_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:16:32.658679+00:00
-- url     : https://prove2.me/theorems/0a8e9e39-6583-5983-8a78-260076b8b1cf
-- title:
--   IDP after dilation gives conformal decompositions (Ligthart, Observation 5)
-- statement:
--   Let $\mathcal A$ be a class of integer constraint matrices that is closed under inverting the sign of columns and has the integer decomposition property (IDP) after an $M$-dilation, $M\ge1$. That is, for every $A\in\mathcal A$ and every integral $b$, the polyhedron $\{x\ge 0: Ax=Mb\}$ has the IDP.
--
--   Let $A\in\mathcal A$ be an $m\times n$ matrix, let $k\ge1$, let $b\in\mathbb Z^m$, and let $x\in\mathbb Z^n$ be an arbitrary integral vector, not necessarily nonnegative, with
--
--   $$Ax=kM\,b.$$
--
--   Then $x$ decomposes as
--
--   $$x=x_1+\cdots+x_k,\qquad x_i\in\mathbb Z^n,\quad x_i\sqsubseteq x,\quad Ax_i=M\,b\ \ (i=1,\dots,k).$$
--
--   Here $x_i\sqsubseteq x$ means that $x_i$ is conformal to $x$: same sign pattern, with $|x_{i,j}|\le|x_j|$. The observation follows by inverting the columns where $x$ is negative and applying the IDP to $|x|$. It is the bridge from the IDP to midpoint and periodic convexity of integer program value functions.
--
--   **Formalization Note** Conformality is stated coordinatewise as $0\le x_{i,j}x_j$ and $|x_{i,j}|\le|x_j|$. The source allows $k\ge0$, but for $k=0$ the claim fails for nonzero kernel vectors, so $k\ge1$ is assumed.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, p. 6, Observation 5 (stated there for k ∈ Z≥0; formalized for k ≥ 1, since for k = 0 a nonzero kernel vector cannot be an empty sum). Uses the platform definitions IDPAfterDilation and ClosedUnderInvertingColumns (Definition 4).

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

namespace IDPDilation

open FourBlockIP.FPT

theorem observation_5 (cls : MatrixClass) (M : ℕ) (hM : 0 < M) (hIDP : IDPAfterDilation cls M)
    (hcls : ClosedUnderInvertingColumns cls) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls) (x : Fin n → ℤ) (k : ℕ) (hk : 0 < k) (b : Fin m → ℤ)
    (hx : (fun i => ∑ j, A i j * x j) = ((k * M : ℕ) : ℤ) • b) :
    ∃ xs : Fin k → Fin n → ℤ, (∀ i j, 0 ≤ xs i j * x j ∧ |xs i j| ≤ |x j|) ∧
      (∀ i, (fun a => ∑ j, A a j * xs i j) = (M : ℤ) • b) ∧ ∑ i, xs i = x := by sorry

end IDPDilation

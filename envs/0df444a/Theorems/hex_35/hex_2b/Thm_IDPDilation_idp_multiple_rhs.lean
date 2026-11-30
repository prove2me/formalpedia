-- Prove2me | Theorems.hex_35.hex_2b.Thm_IDPDilation_idp_multiple_rhs
-- name    : IDPDilation.idp_multiple_rhs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:10:49.911056+00:00
-- url     : https://prove2.me/theorems/352ba90b-917f-5343-ae4a-e9bcdb052f9f
-- title:
--   IDP after an $N$-dilation gives the IDP for $\{y\ge0:Ay=Mc\}$ when $N\mid M$
-- statement:
--   Let $A\in\mathbb Z^{m\times n}$ and let $N\ge1$ be such that $A$ has the IDP after an $N$-dilation, i.e. for every $b\in\mathbb Z^m$ the polyhedron
--
--   $$N\cdot\{x\in\mathbb R^n_{\ge0}:Ax=b\}$$
--
--   has the integer decomposition property. If $M$ is a multiple of $N$, then for every $c\in\mathbb Z^m$ the polyhedron
--
--   $$\{y\in\mathbb R^n_{\ge0}:Ay=M\,c\}$$
--
--   has the integer decomposition property.
--
--   This is the step in the proof of Lemma 17 of Ligthart: 'By assumption, $A'$ has the IDP after an $N$ dilation and $M$ is a multiple of $N$. Thus, the polyhedron $\{y'\in\mathbb R^n_{\ge0}:A'y'=N\cdot(\tfrac MN\cdot[\tilde z_1;0])\}$ has the IDP.' It rests on the scaling identity
--
--   $$N\cdot\{x\ge0:Ax=b\}=\{x\ge0:Ax=Nb\}\qquad(N>0).$$
--
--   **Formalization Note** The polyhedra are written as subsets of $\mathbb R^n$ with the integer matrix cast to the reals; the IDP is the platform predicate `HasIDP`.
-- source:
--   K. Ligthart, Integer decomposition property and dilations (cited as [Lig26] in Koutecký–Lassota–Ligthart, 4-Block IP is in FPT), proof of Lemma 17, p. 18: 'By assumption, A' has the IDP after an N dilation and M is a multiple of N. Thus, the polyhedron {y' in R^n_{>=0} : A'y' = N·(M/N·[z_1;0])} has the IDP.'

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

open scoped Pointwise

namespace IDPDilation

open FourBlockIP.FPT

theorem idp_multiple_rhs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (N M : ℕ) (hN : 0 < N)
    (hNM : N ∣ M)
    (hA : ∀ b : Fin m → ℤ, HasIDP ((N : ℝ) • {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (A i j : ℝ) * x j) = castVec b}))
    (c : Fin m → ℤ) :
    HasIDP {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (A i j : ℝ) * x j) = castVec ((M : ℤ) • c)} := by
  sorry

end IDPDilation

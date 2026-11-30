-- Prove2me | Theorems.hex_04.hex_a4.Thm_IDPDilation_lcm_dvd_dilation_general
-- name    : IDPDilation.lcm_dvd_dilation_general
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:47:34.666867+00:00
-- url     : https://prove2.me/theorems/04a49d9b-a77b-5c55-8def-c20cafaeeac9
-- title:
--   IDP dilations of $\Delta$-bounded $m$-row matrices are multiples of $\mathrm{lcm}\{1,\dots,\Delta^m-1\}$ (Ligthart, Proposition 22)
-- statement:
--   Let $m\ge1$ and $\Delta\ge1$, and let $\mathcal A$ be a class of integer matrices containing every matrix with $m$ rows and entries in $\{-\Delta,\dots,\Delta\}$; this is the class of Lemma 8. If $\mathcal A$ has the integer decomposition property after an $M$-dilation, that is, $\{x\in\mathbb R^n_{\ge0}:Ax=Mb\}$ has the IDP for every $A\in\mathcal A$ and $b\in\mathbb Z^m$, then
--
--   $$\operatorname{lcm}\{1,2,\dots,\Delta^m-1\}\ \Big|\ M .$$
--
--   In particular $M\ge 2^{\Omega(\Delta^m)}$, since $\operatorname{lcm}\{1,\dots,U\}=2^{\Theta(U)}$. This shows that the dilation in Lemma 8, and hence the period in Theorem 1, cannot be taken subexponential in $\Delta^m$.
--
--   The witnesses are the matrices $A_N\in\{-1,0,\dots,\Delta\}^{m\times m}$ for $1\le N\le\Delta^m-1$. The first row of $A_N$ is the base-$\Delta$ digit vector $(a_0(N),\dots,a_{m-1}(N))$ of $N=\sum_ia_i(N)\Delta^i$. Row $i\ge1$ is $\Delta e_{i-1}^\top-e_i^\top$. The polyhedron $\{x\ge0:A_Nx=e_1\}$ consists of the single point $\frac1N(1,\Delta,\dots,\Delta^{m-1})$.
--
--   **Formalization Note** The conclusion is stated as a divisibility, which is the source's actual argument; the asymptotic $2^{\Omega(\Delta m)}$ form is a consequence. The class is only assumed to contain the $\Delta$-bounded $m$-row matrices.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix A, p. 30: the matrix A_N of eq. (22) (base-Δ encoding of N ≤ U = Δ^m − 1) and Proposition 22 with its proof ('lcm{1,2,...,U} divides any M that satisfies the conditions of Lemma 8').

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

open scoped Pointwise

namespace IDPDilation

open FourBlockIP.FPT

theorem lcm_dvd_dilation_general (cls : MatrixClass) (M m Δ : ℕ) (hΔ : 1 ≤ Δ) (hm : 1 ≤ m)
    (hcls : ∀ (n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ), (∀ i j, |A i j| ≤ (Δ : ℤ)) →
      (⟨m, n, A⟩ : SizedMatrix) ∈ cls)
    (h : IDPAfterDilation cls M) : (Finset.Icc 1 (Δ ^ m - 1)).lcm id ∣ M := by sorry

end IDPDilation

-- Prove2me | Theorems.hex_05.hex_52.Thm_IDPDilation_few_columns_idp
-- name    : IDPDilation.few_columns_idp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:40:45.927056+00:00
-- url     : https://prove2.me/theorems/05521869-cb40-5ac9-aaf5-89583fe67fd9
-- title:
--   Matrices with at most $d$ nonzero columns have the IDP after a $2^{O(d\Delta)^d}$-dilation (Ligthart, Corollary 15, height-one case)
-- statement:
--   Let $d,\Delta\in\mathbb Z_{\ge0}$ and put
--
--   $$M=(2(4d+1)\Delta'+1)^d\cdot\operatorname{lcm}\{1,2,\dots,(2(4d+1)\Delta'+1)^d\},\qquad \Delta'=\max(\Delta,1).$$
--
--   Let $A\in\{-\Delta,\dots,\Delta\}^{m\times n}$ be any integer matrix, with any number $m$ of rows and $n$ of columns, of which at most $d$ columns are nonzero. Then for every $b\in\mathbb Z^m$ the dilated polyhedron
--
--   $$M\cdot\{x\in\mathbb R^n_{\ge0}: Ax=b\}$$
--
--   has the integer decomposition property. That is, for every $k\ge0$, every integer point of $k$ times this polyhedron is a sum of $k$ integer points of the polyhedron.
--
--   This is the base case $h=1$ of the induction on topological height in the proof of Corollary 15: matrices with a primal decomposition of topological height one and depth $d$ have at most $d$ nonzero columns. The dilation factor is $M=2^{O(d\Delta)^d}$, independent of $m$ and $n$.
--
--   **Formalization Note** The factor $M$ is the one of the platform's Lemma 8 (`IDPDilation.lemma_8`) for $d$ rows, which is slightly larger than the source's $d\cdot\operatorname{lcm}\{1,\dots,\lfloor(\sqrt d\Delta)^d\rfloor\}$. IDP and the matrix class use the platform definitions `HasIDP` and `IDPAfterDilation`.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix B, p. 35, proof of Corollary 15, base case h = 1: 'For topological height h = 1 and any depth d, such matrices have at most d nonzero columns. Following the arguments from Lemma 8, it is seen that these matrices have the IDP after an M dilation'; uses Lemma 8 (p. 8). Cited as [Lig26] in the mission source.

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

namespace IDPDilation

open FourBlockIP.FPT

theorem few_columns_idp (d Δ : ℕ) :
    IDPAfterDilation {S : SizedMatrix | (∀ i j, |S.2.2 i j| ≤ (Δ : ℤ)) ∧
      (Finset.univ.filter (fun j => ∃ i, S.2.2 i j ≠ 0)).card ≤ d}
      ((2 * (4 * d + 1) * max Δ 1 + 1) ^ d *
        (Finset.Icc 1 ((2 * (4 * d + 1) * max Δ 1 + 1) ^ d)).lcm id) := by sorry

end IDPDilation

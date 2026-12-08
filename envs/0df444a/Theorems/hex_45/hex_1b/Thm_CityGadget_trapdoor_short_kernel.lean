-- Prove2me | Theorems.hex_45.hex_1b.Thm_CityGadget_trapdoor_short_kernel
-- name    : CityGadget.trapdoor_short_kernel
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:31:01.986927+00:00
-- url     : https://prove2.me/theorems/451b7d15-9152-509f-94dc-ddb97a2d7727
-- title:
--   A G-trapdoor yields short kernel vectors (SIS solutions)
-- statement:
--   Let $n,k,\bar m\in\mathbb{N}$, $q=2^k$, and let $G=I_n\otimes(1,2,\dots,2^{k-1})\in\mathbb{Z}_q^{n\times nk}$ be the gadget matrix, with columns indexed by pairs $(i,j)$, $i<n$, $j<k$. For $\bar A\in\mathbb{Z}_q^{n\times\bar m}$, an integer matrix $R\in\mathbb{Z}^{\bar m\times nk}$ and a tag $H\in\mathbb{Z}_q^{n\times n}$ put $A=[\,\bar A\mid HG-\bar AR\,]\in\mathbb{Z}_q^{n\times(\bar m+nk)}$ and $T=\begin{bmatrix}R\\ I\end{bmatrix}\in\mathbb{Z}^{(\bar m+nk)\times nk}$. Let $i<n$ and $j+1<k$, and let $x=T\cdot(2e_{(i,j)}-e_{(i,j+1)})\in\mathbb{Z}^{\bar m+nk}$. Then
--
--   1. $A\,x=0\pmod q$;
--   2. $x\not\equiv 0\pmod q$;
--   3. $|x_a|\le 2|R_{a,(i,j)}|+|R_{a,(i,j+1)}|$ for every index $a$ of the top block;
--   4. $|x_p|\le 2$ for every index $p$ of the bottom block.
--
--   The tag $H$ is arbitrary. So a trapdoor yields short nonzero solutions of the SIS problem for $A$.
--
--   **Formalization Note.** $x$ is `trapKer R i j hj`; the hypothesis $j+1<k$ forces $k\ge2$.
-- source:
--   D. Micciancio, C. Peikert, Trapdoors for Lattices: Simpler, Tighter, Faster, Smaller, EUROCRYPT 2012, https://eprint.iacr.org/2011/501 (cf. §4–5; cited by content, internal item numbers not checked)

import Mathlib
import Definitions.hex_f0.hex_e3.Def_CityGadget

namespace CityGadget

open Matrix

/-- **A G-trapdoor yields short kernel vectors (SIS solutions)** (cf. Micciancio–Peikert 2012, §4–5):
for `A = [Ā | H·G − Ā·R]` (any tag `H`) and `j + 1 < k`, the integer vector
`x = [R; I]·(2·e_(i,j) − e_(i,j+1))` satisfies `A x = 0 (mod q)`, is nonzero modulo `q`,
and has entries bounded by `2|R_(a,(i,j))| + |R_(a,(i,j+1))|` (top) and `2` (bottom). -/
theorem trapdoor_short_kernel {n k mbar : ℕ} (Abar : Matrix (Fin n) (Fin mbar) (Zq k))
    (R : Matrix (Fin mbar) (Fin n × Fin k) ℤ) (H : Matrix (Fin n) (Fin n) (Zq k))
    (i : Fin n) (j : ℕ) (hj : j + 1 < k) :
    trapA Abar R H *ᵥ castVec k (trapKer R i j hj) = 0 ∧
      castVec k (trapKer R i j hj) ≠ 0 ∧
      (∀ a, |trapKer R i j hj (Sum.inl a)| ≤
        2 * |R a (i, ⟨j, by omega⟩)| + |R a (i, ⟨j + 1, hj⟩)|) ∧
      (∀ p, |trapKer R i j hj (Sum.inr p)| ≤ 2) := by sorry

end CityGadget

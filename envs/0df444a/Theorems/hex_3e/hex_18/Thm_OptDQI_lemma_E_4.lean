-- Prove2me | Theorems.hex_3e.hex_18.Thm_OptDQI_lemma_E_4
-- name    : OptDQI.lemma_E_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:59.979813+00:00
-- url     : https://prove2.me/theorems/3e182002-f56c-5dd6-96a2-9b05bbf39950
-- title:
--   Lemma E.4 — proxy expression for four-term mixed formulas
-- statement:
--   Let $k$ be a positive integer, $a,b,c\in\mathbb F_2^{2k}$ and $W\subseteq\mathbb F_2^{2k}$ a linear subspace such that the four affine subspaces
--
--   $$
--   A_{00}=a+W,\quad A_{01}=a+b+W,\quad A_{10}=a+c+W,\quad A_{11}=a+b+c+W
--   $$
--
--   are pairwise disjoint. Then there exist two disjoint sets $B_1,B_2$, each either empty or affine, such that
--
--   $$
--   |A_{00}\cap S_k|+|A_{01}\cap S_k|+|A_{10}\cap S_k|+|A_{11}\cap R_k|=|B_1|+2\,|B_2\cap S_k|\qquad\text{and}\qquad |B_1|+|B_2|=2\,|W|.
--   $$
--
--   It is the four-term analogue of Lemma IV.2, used for the case $\dim\pi_1(A)=2$ of Lemma IV.3.
--
--   Differences from the source:
--   - encoding: $\mathbb F_2^{2k}$ with coordinates $x_1,\dots,x_{2k}$ and $S_k$ via $\sum_i x_ix_{i+k}$ → pairs $(x,y)\in\mathbb F_2^k\times\mathbb F_2^k$ with $y_i=x_{i+k}$, $R_k,S_k$ as in (10)-(11); reason: the paper's own equivalent form (10)-(11) of the same sets; same instances
--   - encoding: sets $B_1,B_2$ each either empty or affine → `B₁ B₂ : AffineSubspace` (Mathlib's `⊥` is the empty set); reason: Mathlib affine subspaces are exactly the empty set and the cosets of linear subspaces; same objects
--   - encoding: four disjoint affine subspaces $A_{00},\dots,A_{11}$ → `Pairwise` disjointness of the four `AffineSubspace.mk'` carriers indexed by `Fin 4`; reason: same hypothesis
-- source:
--   Khattar, Shutty, Gidney, Zalcman, Yosri, Maslov, Babbush, Jordan, Verifiable Quantum Advantage via Optimized DQI Circuits, arXiv:2510.10967v2, p. 52, Lemma E.4, eq. (E33)

import Mathlib
import Definitions.hex_7a.hex_64.Def_OptDQI_Bent

namespace OptDQI

/-- Lemma E.4 (Proxy expression for mixed recursive structure formulas with four terms;
arXiv:2510.10967v2, p. 52). Let $k$ be a positive integer, $a, b, c \in \mathbb F_2^{2k}$ and $W$ a linear
subspace such that the four affine subspaces $A_{00} = a + W$, $A_{01} = a + b + W$, $A_{10} = a + c + W$,
$A_{11} = a + b + c + W$ are pairwise disjoint. There are two disjoint sets $B_1, B_2$, each empty or affine,
with $|A_{00} \cap S_k| + |A_{01} \cap S_k| + |A_{10} \cap S_k| + |A_{11} \cap R_k| = |B_1| + 2|B_2 \cap S_k|$
(E33) and $|B_1| + |B_2| = 2|W|$. -/
theorem lemma_E_4 (k : ℕ) (hk : 1 ≤ k) (a b c : V k) (W : Submodule (ZMod 2) (V k))
    (hdisj : Pairwise fun i j : Fin 4 =>
      Disjoint (![AffineSubspace.mk' a W, AffineSubspace.mk' (a + b) W, AffineSubspace.mk' (a + c) W,
          AffineSubspace.mk' (a + b + c) W] i : Set (V k))
        (![AffineSubspace.mk' a W, AffineSubspace.mk' (a + b) W, AffineSubspace.mk' (a + c) W,
          AffineSubspace.mk' (a + b + c) W] j : Set (V k))) :
    ∃ B₁ B₂ : AffineSubspace (ZMod 2) (V k),
      Disjoint (B₁ : Set (V k)) (B₂ : Set (V k)) ∧
      ((AffineSubspace.mk' a W : Set (V k)) ∩ Sset k).ncard +
          ((AffineSubspace.mk' (a + b) W : Set (V k)) ∩ Sset k).ncard +
          ((AffineSubspace.mk' (a + c) W : Set (V k)) ∩ Sset k).ncard +
          ((AffineSubspace.mk' (a + b + c) W : Set (V k)) ∩ Rset k).ncard =
        (B₁ : Set (V k)).ncard + 2 * ((B₂ : Set (V k)) ∩ Sset k).ncard ∧
      (B₁ : Set (V k)).ncard + (B₂ : Set (V k)).ncard = 2 * (W : Set (V k)).ncard := by sorry

end OptDQI

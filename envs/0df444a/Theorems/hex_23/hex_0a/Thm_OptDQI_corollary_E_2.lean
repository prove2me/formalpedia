-- Prove2me | Theorems.hex_23.hex_0a.Thm_OptDQI_corollary_E_2
-- name    : OptDQI.corollary_E_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:58.904483+00:00
-- url     : https://prove2.me/theorems/230a53dd-0640-5076-aae0-2ba63ebab0ea
-- title:
--   Corollary E.2 — conditional bound for four-term mixed formulas
-- statement:
--   Let $e\ge1$ and $k>1$ be integers. Suppose that $|B\cap S_{k-1}|\le 2^{\dim B-1}+2^{k-3}$ for every affine subspace $B$ of $\mathbb F_2^{2k-2}$ with $\dim B\in\{e,e+1\}$. Then
--
--   $$
--   |A_{00}\cap S_{k-1}|+|A_{01}\cap S_{k-1}|+|A_{10}\cap S_{k-1}|+|A_{11}\cap R_{k-1}|\le 2^{e+1}+2^{k-2}
--   $$
--
--   for any four pairwise disjoint affine subspaces $A_{00}=a+W$, $A_{01}=a+b+W$, $A_{10}=a+c+W$, $A_{11}=a+b+c+W$, where $W\subseteq\mathbb F_2^{2k-2}$ is an $e$-dimensional linear subspace and $a,b,c\in\mathbb F_2^{2k-2}$.
--
--   This is the form in which Lemma E.4 enters the inductive proof of Lemma IV.3.
--
--   Differences from the source:
--   - encoding: $\mathbb F_2^{2k}$ with coordinates $x_1,\dots,x_{2k}$ and $S_k$ via $\sum_i x_ix_{i+k}$ → pairs $(x,y)\in\mathbb F_2^k\times\mathbb F_2^k$ with $y_i=x_{i+k}$, $R_k,S_k$ as in (10)-(11); reason: the paper's own equivalent form (10)-(11) of the same sets; same instances
--   - encoding: a $d$-dimensional affine subspace $A$ of $\mathbb F_2^{2k}$ → a Mathlib `AffineSubspace` that is nonempty, with $\dim A$ the `finrank` of its direction; reason: Mathlib's affine subspaces include the empty one, which the paper's do not; nonemptiness is required, so the instances are the same
--   - encoding: bounds with exponents such as $2^{k-3}$, $2^{\dim B-1}$ → real-valued bounds with integer exponents (`zpow`); reason: natural-number subtraction would truncate $2^{k-3}$ at $k=2$ to $1$ instead of $1/2$; same values as the paper
--   - encoding: four disjoint affine subspaces of the given form → `Pairwise` disjointness of the four carriers indexed by `Fin 4`; reason: same hypothesis
-- source:
--   Khattar, Shutty, Gidney, Zalcman, Yosri, Maslov, Babbush, Jordan, Verifiable Quantum Advantage via Optimized DQI Circuits, arXiv:2510.10967v2, p. 55, Corollary E.2, eq. (E84)

import Mathlib
import Definitions.hex_7a.hex_64.Def_OptDQI_Bent

namespace OptDQI

/-- Corollary E.2 (Bound for mixed recursive structure formulas with four terms; arXiv:2510.10967v2,
p. 55). Let $e \ge 1$ and $k > 1$ be integers. If $|B \cap S_{k-1}| \le 2^{\dim B - 1} + 2^{k-3}$ for every
nonempty affine subspace $B \subseteq \mathbb F_2^{2k-2}$ with $\dim B \in \{e, e+1\}$, then
$|A_{00} \cap S_{k-1}| + |A_{01} \cap S_{k-1}| + |A_{10} \cap S_{k-1}| + |A_{11} \cap R_{k-1}| \le
2^{e+1} + 2^{k-2}$ for any four pairwise disjoint affine subspaces $A_{00} = a + W$, $A_{01} = a + b + W$,
$A_{10} = a + c + W$, $A_{11} = a + b + c + W$ with $W \subseteq \mathbb F_2^{2k-2}$ an $e$-dimensional linear
subspace and $a, b, c \in \mathbb F_2^{2k-2}$. -/
theorem corollary_E_2 (e k : ℕ) (he : 1 ≤ e) (hk : 1 < k)
    (hB : ∀ B : AffineSubspace (ZMod 2) (V (k - 1)), (B : Set (V (k - 1))).Nonempty →
      (Module.finrank (ZMod 2) B.direction = e ∨ Module.finrank (ZMod 2) B.direction = e + 1) →
      ((((B : Set (V (k - 1))) ∩ Sset (k - 1)).ncard : ℝ) ≤
        (2 : ℝ) ^ ((Module.finrank (ZMod 2) B.direction : ℤ) - 1) + (2 : ℝ) ^ ((k : ℤ) - 3)))
    (a b c : V (k - 1)) (W : Submodule (ZMod 2) (V (k - 1)))
    (hW : Module.finrank (ZMod 2) W = e)
    (hdisj : Pairwise fun i j : Fin 4 =>
      Disjoint (![AffineSubspace.mk' a W, AffineSubspace.mk' (a + b) W, AffineSubspace.mk' (a + c) W,
          AffineSubspace.mk' (a + b + c) W] i : Set (V (k - 1)))
        (![AffineSubspace.mk' a W, AffineSubspace.mk' (a + b) W, AffineSubspace.mk' (a + c) W,
          AffineSubspace.mk' (a + b + c) W] j : Set (V (k - 1)))) :
    ((((AffineSubspace.mk' a W : Set (V (k - 1))) ∩ Sset (k - 1)).ncard : ℝ) +
        (((AffineSubspace.mk' (a + b) W : Set (V (k - 1))) ∩ Sset (k - 1)).ncard : ℝ) +
        (((AffineSubspace.mk' (a + c) W : Set (V (k - 1))) ∩ Sset (k - 1)).ncard : ℝ) +
        (((AffineSubspace.mk' (a + b + c) W : Set (V (k - 1))) ∩ Rset (k - 1)).ncard : ℝ)) ≤
      (2 : ℝ) ^ (e + 1) + (2 : ℝ) ^ ((k : ℤ) - 2) := by sorry

end OptDQI

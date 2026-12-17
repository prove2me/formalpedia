-- Prove2me | Theorems.hex_37.hex_dd.Thm_OptDQI_corollary_IV_1
-- name    : OptDQI.corollary_IV_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:54.376457+00:00
-- url     : https://prove2.me/theorems/37dddea8-2419-58ef-abd8-d21105f5d833
-- title:
--   Corollary IV.1 — conditional bound for two-term mixed formulas
-- statement:
--   Let $e\ge1$ and $k>1$ be integers. Suppose that
--
--   $$
--   |B\cap S_{k-1}|\le 2^{\dim B-1}+2^{k-3}
--   $$
--
--   for every affine subspace $B$ of $\mathbb F_2^{2k-2}$ with $\dim B\in\{e-1,e\}$. Then for every pair of $e$-dimensional affine subspaces $A_1=a_1+W$, $A_2=a_2+W$ of $\mathbb F_2^{2k-2}$ that are translates of the same linear subspace $W$,
--
--   $$
--   |A_1\cap R_{k-1}|+|A_2\cap S_{k-1}|\le 2^e+2^{k-2}.
--   $$
--
--   This is the form in which Lemma IV.2 enters the inductive proof of Lemma IV.3.
--
--   Differences from the source:
--   - encoding: $\mathbb F_2^{2k}$ with coordinates $x_1,\dots,x_{2k}$ and $S_k$ via $\sum_i x_ix_{i+k}$ → pairs $(x,y)\in\mathbb F_2^k\times\mathbb F_2^k$ with $y_i=x_{i+k}$, $R_k,S_k$ as in (10)-(11); reason: the paper's own equivalent form (10)-(11) of the same sets; same instances
--   - encoding: a $d$-dimensional affine subspace $A$ of $\mathbb F_2^{2k}$ → a Mathlib `AffineSubspace` that is nonempty, with $\dim A$ the `finrank` of its direction; reason: Mathlib's affine subspaces include the empty one, which the paper's do not; nonemptiness is required, so the instances are the same
--   - encoding: bounds with exponents such as $2^{k-3}$, $2^{\dim B-1}$ → real-valued bounds with integer exponents (`zpow`); reason: natural-number subtraction would truncate $2^{k-3}$ at $k=2$ to $1$ instead of $1/2$; same values as the paper
--   - encoding: $\dim B\in\{e-1,e\}$ → `finrank B.direction + 1 = e ∨ finrank B.direction = e`; reason: avoids natural-number subtraction; same condition since $e\ge1$
-- source:
--   Khattar, Shutty, Gidney, Zalcman, Yosri, Maslov, Babbush, Jordan, Verifiable Quantum Advantage via Optimized DQI Circuits, arXiv:2510.10967v2, p. 25, Corollary IV.1, eq. (52)

import Mathlib
import Definitions.hex_7a.hex_64.Def_OptDQI_Bent

namespace OptDQI

/-- Corollary IV.1 (Bound for mixed recursive structure formulas with two terms; arXiv:2510.10967v2,
p. 25). Let $e \ge 1$ and $k > 1$ be integers. If $|B \cap S_{k-1}| \le 2^{\dim B - 1} + 2^{k-3}$ for every
nonempty affine subspace $B \subseteq \mathbb F_2^{2k-2}$ with $\dim B \in \{e-1, e\}$, then
$|A_1 \cap R_{k-1}| + |A_2 \cap S_{k-1}| \le 2^e + 2^{k-2}$ for all $e$-dimensional $A_1 = a_1 + W$,
$A_2 = a_2 + W$ in $\mathbb F_2^{2k-2}$ that are translates of the same linear subspace $W$.
(Bounds in $\mathbb R$ with integer exponents: $2^{k-3} = 1/2$ at $k = 2$.) -/
theorem corollary_IV_1 (e k : ℕ) (he : 1 ≤ e) (hk : 1 < k)
    (hB : ∀ B : AffineSubspace (ZMod 2) (V (k - 1)), (B : Set (V (k - 1))).Nonempty →
      (Module.finrank (ZMod 2) B.direction + 1 = e ∨ Module.finrank (ZMod 2) B.direction = e) →
      ((((B : Set (V (k - 1))) ∩ Sset (k - 1)).ncard : ℝ) ≤
        (2 : ℝ) ^ ((Module.finrank (ZMod 2) B.direction : ℤ) - 1) + (2 : ℝ) ^ ((k : ℤ) - 3)))
    (a₁ a₂ : V (k - 1)) (W : Submodule (ZMod 2) (V (k - 1)))
    (hW : Module.finrank (ZMod 2) W = e) :
    ((((AffineSubspace.mk' a₁ W : Set (V (k - 1))) ∩ Rset (k - 1)).ncard : ℝ) +
        (((AffineSubspace.mk' a₂ W : Set (V (k - 1))) ∩ Sset (k - 1)).ncard : ℝ)) ≤
      (2 : ℝ) ^ e + (2 : ℝ) ^ ((k : ℤ) - 2) := by sorry

end OptDQI

-- Prove2me | Theorems.hex_24.hex_67.Thm_FullHolant_Supplement_lemma_F_6_22_xor_block_irreducible
-- name    : FullHolant.Supplement.lemma_F_6_22_xor_block_irreducible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:44:38.808131+00:00
-- url     : https://prove2.me/theorems/24678ea7-30bf-5d45-a023-2847e47fbbec
-- title:
--   Lemma F.6.22 (proof, observation O1) — an $ij$-xor restriction joins two $X$-edges into an irreducible four-variable block
-- statement:
--   This lemma makes precise the phrase "joins those edges into one block of four variables" in observation (O1) of the proof of Lemma F.6.22.
--
--   1. **A complementary pair does not split.** Let $T$ be an $n$-ary signature supported on a complementary pair $\{z,\bar z\}$, with $T(z)\ne0\ne T(\bar z)$. Let $S$ be a proper nonempty subset of the variables. Then $T$ is not a product
--   $$T(x)=f(x_S)\,g(x_{S^{c}}).$$
--   So a complementary-pair (CP) signature has no nontrivial tensor factorization.
--   2. **The xor restriction of two edges.** Let $B_1,B_2$ be nonsingular anti-diagonal binaries, so that $B_k(u,v)=0$ exactly when $u=v$. Let $\xi\in\{0,1\}$. Consider the quaternary block on variables $(x_i,x_a,x_j,x_b)$
--   $$Q(x_i,x_a,x_j,x_b)=B_1(x_i,x_a)\,B_2(x_j,x_b)\,\mathbf 1[x_i\oplus x_j=\xi],$$
--   obtained from two matching edges $\{i,a\}$ and $\{j,b\}$ of an $X$-type matching product by imposing $x_i\oplus x_j=\xi$. Then $Q$ is supported on the complementary pair $\{(0,1,\xi,\bar\xi),(1,0,\bar\xi,\xi)\}$. By item 1, $Q$ admits no nontrivial tensor factorization.
--
--   In the proof of Lemma F.6.22, a contraction $G$ is an $X$-matching product in which $i$ and $j$ lie on different edges. Each $ij$-xor restriction of $G$ therefore has an irreducible four-variable block through $i,j$, and leaves every other binary factor unchanged. By uniqueness of irreducible factorization this identifies the block of four variables (O1) in both restrictions.
--
--   **Formalization Note.** A factor depending only on the variables in $S$ is a function $f$ on full strings with $f(x)=f(y)$ whenever $x,y$ agree on $S$. Variables of the block in item 2 are indexed $0,1,2,3$ in the order $(i,a,j,b)$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.6.22, observation (O1) ('i,j belong to different matching edges in G. Either xor restriction joins those edges into one block of four variables and leaves every other binary factor unchanged.'), p.F-45 (PDF p.63); irreducibility and uniqueness of factorization as defined on p.F-8 (PDF p.26).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_22_xor_block_irreducible :
    (∀ (n : ℕ) (T : (Fin n → Bool) → ℂ) (z : Fin n → Bool),
      T z ≠ 0 → T (fun i => !z i) ≠ 0 →
      (∀ x, T x ≠ 0 → x = z ∨ x = fun i => !z i) →
      ∀ S : Finset (Fin n), (∃ i, i ∈ S) → (∃ j, j ∉ S) →
      ¬ ∃ f g : (Fin n → Bool) → ℂ, (∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) ∧
        (∀ x y, (∀ i, i ∉ S → x i = y i) → g x = g y) ∧ ∀ x, T x = f x * g x) ∧
    (∀ (B₁ B₂ : Bool → Bool → ℂ) (ξ : Bool),
      (∀ u v, B₁ u v = 0 ↔ u = v) → (∀ u v, B₂ u v = 0 ↔ u = v) →
      ∀ S : Finset (Fin 4), (∃ i, i ∈ S) → (∃ j, j ∉ S) →
      ¬ ∃ f g : (Fin 4 → Bool) → ℂ, (∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) ∧
        (∀ x y, (∀ i, i ∉ S → x i = y i) → g x = g y) ∧
        ∀ x, B₁ (x 0) (x 1) * B₂ (x 2) (x 3) * (if (x 0 ^^ x 2) = ξ then 1 else 0) =
          f x * g x) := by sorry

end FullHolant.Supplement

-- Prove2me | Theorems.hex_46.hex_33.Thm_FourBlockIP_Prop12_half_integral
-- name    : FourBlockIP.Prop12.half_integral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:57:28.010987+00:00
-- url     : https://prove2.me/theorems/46333159-ce94-5c71-9feb-f7194595cf39
-- title:
--   Vertices of the counterexample polyhedra are half-integral (KLL, Proposition 12)
-- statement:
--   This is the first bullet of Proposition 12 of the source: the polyhedra of the counterexample construction are $\tfrac12$-integral.
--
--   Let $T\ge 1$ and $k=2T+1$. Let $S\in\{0,1\}^{k\times k}$ be the cyclic shift ($S_{ij}=1$ iff $i\equiv j+1 \pmod k$) and $Q=\sum_{i=0}^{k-1}(-S)^i\in\{-1,1\}^{k\times k}$. Explicitly, $Q_{ac}=(-1)^{(a-c)\bmod k}$ for $a,c\in\{0,\dots,k-1\}$. Let $A\in\{-1,0,1\}^{(k^2+1)\times 2k}$ be the matrix with $k$ stacked copies of the block row $[\,Q\;\; -I\,]$ followed by the row $[\,\mathbf 1^\top\;\; 0^\top\,]$. Row $r<k^2$ of $A$ is row $r \bmod k$ of $[Q\;-I]$. For $b\in\mathbb Z^{k^2+1}$ put
--
--   $$P_b=\{\,y\in\mathbb R^{2k+(k^2+1)}_{\ge 0} : [A,\,I]\,y=b\,\}.$$
--
--   Then for every integral right-hand side $b\in\mathbb Z^{k^2+1}$, every extreme point (vertex) $y$ of $P_b$ is $\tfrac12$-integral:
--
--   $$y\in\tfrac12\mathbb Z^{2k+(k^2+1)}.$$
--
--   Together with the companion theorem on the failure of the integer decomposition property for $M\cdot P_{b^*}$, $1\le M\le T$, this shows that $\tfrac12$-integrality of all polyhedra $P_b$ does not imply the IDP for small dilations.
--
--   **Formalization Note** The variables are ordered as $(x,u)\in\mathbb R^{2k}$ followed by the slack vector $s\in\mathbb R^{k^2+1}$. The matrix $A$ and the family $P_b$ are given inline as `let` bindings, identical to those of `FourBlockIP.Prop12.counterexample`. Extreme points are Mathlib's `Set.extremePoints ℝ`, and $\tfrac12$-integrality means every coordinate equals $n/2$ for some integer $n$.
-- source:
--   KLL 4-Block IP is in FPT, Appendix A, Proposition 12 (first bullet) and its proof, p. 18-19

import Mathlib

namespace FourBlockIP.Prop12

theorem half_integral (T : ℕ) (hT : 1 ≤ T) :
    let K := 2 * T + 1
    let A : Matrix (Fin (K * K + 1)) (Fin (K + K)) ℤ := fun r c =>
      if r.val < K * K then
        (if c.val < K then
          (if c.val ≤ r.val % K then (-1) ^ (r.val % K - c.val)
            else (-1) ^ (r.val % K + K - c.val))
        else if c.val = K + r.val % K then -1 else 0)
      else (if c.val < K then 1 else 0)
    let P : (Fin (K * K + 1) → ℤ) → Set (Fin (K + K + (K * K + 1)) → ℝ) := fun b =>
      {y | (∀ j, 0 ≤ y j) ∧ ∀ r, (∑ c, (A r c : ℝ) * y (Fin.castAdd (K * K + 1) c)) +
        y (Fin.natAdd (K + K) r) = b r}
    ∀ b : Fin (K * K + 1) → ℤ, ∀ y ∈ Set.extremePoints ℝ (P b), ∀ j, ∃ n : ℤ, y j = n / 2 := by sorry

end FourBlockIP.Prop12

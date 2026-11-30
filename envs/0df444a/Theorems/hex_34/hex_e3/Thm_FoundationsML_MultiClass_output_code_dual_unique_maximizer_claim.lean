-- Prove2me | Theorems.hex_34.hex_e3.Thm_FoundationsML_MultiClass_output_code_dual_unique_maximizer_claim
-- name    : FoundationsML.MultiClass.output_code_dual_unique_maximizer_claim
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:37:57.359667+00:00
-- url     : https://prove2.me/theorems/34e31210-8062-52b6-a74c-79d18e965b3c
-- title:
--   The dual output-code program (20) has a single optimal solution, as claimed (Crammer–Singer, Sec. 5.2; false)
-- statement:
--   This records a claim of Crammer and Singer, *On the Learnability and Design of Output Codes for Multiclass Problems* (COLT 2000), Section 5.2, p. 40, exactly as stated after the dual program (20): "It is easy to verify that $\mathcal Q(\eta)$ is strictly convex in $\eta$. Since the constraints are linear the above problem has a single optimal solution." **The statement is false.**
--
--   Setting: $\beta>0$, $m$ examples with labels $y_i\in\{1,\dots,k\}$ and binary-classifier outputs $h_i\in\mathbb R^l$, and $b_{i,r}=1-\delta_{y_i,r}$ (Eq. (11)). The dual objective is
--
--   $$
--   \mathcal Q(\eta)=-\frac1{2\beta}\sum_{r=1}^k\Big\|\sum_{i=1}^m h_i(\delta_{y_i,r}-\eta_{i,r})\Big\|^2+\sum_{i,r}\eta_{i,r}\,b_{i,r},
--   $$
--
--   maximized over $\eta\ge0$ with $\sum_r\eta_{i,r}=1$ for every $i$. The claim is that any two maximizers coincide.
--
--   $\mathcal Q$ is concave, but in general not strictly. When the vectors $h_i$ are degenerate, for example all zero, $\mathcal Q$ is linear, and with $k\ge3$ classes the maximizer is not unique. Uniqueness does hold in the part of $\eta$ that determines the code $\bar M_r=\beta^{-1}\sum_ih_i(\delta_{y_i,r}-\eta_{i,r})$ when the Gram matrix of the $h_i$ is positive definite.
--
--   **Formalization Note** The claim is stated for all $m,k,l$, $\beta>0$, $h$ and $y$, with $b_{i,r}=1-\delta_{y_i,r}$ substituted.
-- source:
--   Crammer and Singer, On the Learnability and Design of Output Codes for Multiclass Problems, COLT 2000, https://www.learningtheory.org/colt2000/papers/CrammerSinger.pdf, Section 5.2, p. 40, sentence after Eq. (20): Q(eta) strictly convex, hence a single optimal solution; b_{i,r} from Eq. (11)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem output_code_dual_unique_maximizer_claim (m k l : ℕ) (β : ℝ) (hβ : 0 < β) (h : Fin m → Fin l → ℝ) (y : Fin m → Fin k) :
    let δ : Fin m → Fin k → ℝ := fun i r => if y i = r then 1 else 0
    let Q : (Fin m → Fin k → ℝ) → ℝ := fun η =>
      -(1 / (2 * β)) * ∑ r, ∑ t, (∑ i, h i t * (δ i r - η i r)) ^ 2 +
        ∑ i, ∑ r, η i r * (1 - δ i r)
    let DF : (Fin m → Fin k → ℝ) → Prop := fun η => (∀ i r, 0 ≤ η i r) ∧ ∀ i, ∑ r, η i r = 1
    ∀ η η', DF η → DF η' → (∀ ζ, DF ζ → Q ζ ≤ Q η) → (∀ ζ, DF ζ → Q ζ ≤ Q η') → η = η' := by sorry

end FoundationsML.MultiClass

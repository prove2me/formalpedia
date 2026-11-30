-- Prove2me | Theorems.hex_2a.hex_6a.Thm_FoundationsML_MultiClass_weston_watkins_two_class_reduces_to_binary_svm
-- name    : FoundationsML.MultiClass.weston_watkins_two_class_reduces_to_binary_svm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:15:32.840666+00:00
-- url     : https://prove2.me/theorems/2a6a7627-cd6d-5d99-8012-aa81e60a66ab
-- title:
--   Weston–Watkins multi-class SVM with $k=2$ reduces exactly to the binary SVM ($w_1=-w_2$, $\xi=2\zeta$, optimal value doubled)
-- statement:
--   This formalizes the first remark after the multi-class SVM of Weston and Watkins (*Support vector machines for multi-class pattern recognition*, ESANN 1999, Section 3, p. 220): for $k=2$ classes, their formulation reduces exactly to the binary SVM.
--
--   **Setting.** Let $x_1,\dots,x_\ell$ be points of a real inner product space with labels $y_i\in\{1,2\}$, and let $C\in\mathbb R$. The Weston–Watkins problem (2)–(3) with $k=2$ minimizes
--   $$
--   \phi(w,b,\xi)=\frac12\sum_{m=1}^2\|w_m\|^2+C\sum_{i=1}^\ell\sum_{m\neq y_i}\xi_i^m
--   $$
--   subject to, for all $i$ and $m\neq y_i$,
--   $$
--   \langle w_{y_i},x_i\rangle+b_{y_i}\ \ge\ \langle w_m,x_i\rangle+b_m+2-\xi_i^m,\qquad\xi_i^m\ge0 .
--   $$
--   The binary SVM, with labels $s_i=+1$ for class $1$ and $s_i=-1$ for class $2$, minimizes $\frac12\|v\|^2+C\sum_i\zeta_i$ subject to $s_i(\langle v,x_i\rangle+\beta)\ge1-\zeta_i$ and $\zeta_i\ge0$.
--
--   **Statement.**
--
--   1. Every feasible $(w,b,\xi)$ gives a feasible binary point $v=\frac12(w_1-w_2)$, $\beta=\frac12(b_1-b_2)$, $\zeta_i=\frac12\xi_i^{m}$ ($m\neq y_i$) with
--   $$
--   2\Big(\tfrac12\|v\|^2+C\sum_i\zeta_i\Big)\le\phi(w,b,\xi).
--   $$
--   2. Every feasible binary $(v,\beta,\zeta)$ gives the feasible point $w_1=v$, $w_2=-v$, $b_1=\beta$, $b_2=-\beta$, $\xi_i=2\zeta_i$, whose objective is exactly twice the binary objective. With these parameters, the decision rule (4) chooses class $1$ exactly when $\langle v,x\rangle+\beta>0$.
--
--   Consequently the optimal value of the $k=2$ Weston–Watkins problem is twice that of the binary SVM, and optimal solutions correspond through $w_1=-w_2$, $b_1=-b_2$, $\xi=2\zeta$. This is the paper's identification $w_1=-w_2$, $b_1=-b_2$, $\xi_i=\frac12\xi_i^{\,\cdot}$.
-- source:
--   Weston and Watkins, Support Vector Machines for Multi-Class Pattern Recognition, ESANN 1999, pp. 219-224, https://www.esann.org/sites/default/files/proceedings/legacy/es1999-461.pdf, Section 3, Eqs. (2)-(4) and the remark 'for k = 2 this formulation reduces exactly to the binary SVM solution' (p. 220)

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem weston_watkins_two_class_reduces_to_binary_svm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {l : ℕ}
    (x : Fin l → E) (y : Fin l → Fin 2) (C : ℝ) :
    -- (a) every feasible point of the k = 2 Weston–Watkins problem yields a feasible binary SVM
    --     point with at most half the objective
    (∀ (w : Fin 2 → E) (b : Fin 2 → ℝ) (ξ : Fin l → Fin 2 → ℝ),
      (∀ i m, m ≠ y i → 0 ≤ ξ i m) →
      (∀ i m, m ≠ y i → inner ℝ (w m) (x i) + b m + 2 - ξ i m ≤ inner ℝ (w (y i)) (x i) + b (y i)) →
      ∃ (v : E) (β : ℝ) (ζ : Fin l → ℝ),
        (∀ i, 0 ≤ ζ i) ∧
        (∀ i, 1 - ζ i ≤ (if y i = 0 then (1 : ℝ) else -1) * (inner ℝ v (x i) + β)) ∧
        2 * (1 / 2 * ‖v‖ ^ 2 + C * ∑ i, ζ i) ≤
          1 / 2 * ∑ m, ‖w m‖ ^ 2 + C * ∑ i, ∑ m, (if m = y i then 0 else ξ i m)) ∧
    -- (b) every feasible binary SVM point yields a feasible Weston–Watkins point
    --     (w₁ = -w₂, b₁ = -b₂, ξ = 2ζ) with exactly twice the objective
    (∀ (v : E) (β : ℝ) (ζ : Fin l → ℝ), (∀ i, 0 ≤ ζ i) →
      (∀ i, 1 - ζ i ≤ (if y i = 0 then (1 : ℝ) else -1) * (inner ℝ v (x i) + β)) →
      let w : Fin 2 → E := ![v, -v]
      let b : Fin 2 → ℝ := ![β, -β]
      let ξ : Fin l → Fin 2 → ℝ := fun i _ => 2 * ζ i
      (∀ i m, m ≠ y i → 0 ≤ ξ i m) ∧
      (∀ i m, m ≠ y i → inner ℝ (w m) (x i) + b m + 2 - ξ i m ≤ inner ℝ (w (y i)) (x i) + b (y i)) ∧
      1 / 2 * ∑ m, ‖w m‖ ^ 2 + C * ∑ i, ∑ m, (if m = y i then 0 else ξ i m) =
        2 * (1 / 2 * ‖v‖ ^ 2 + C * ∑ i, ζ i) ∧
      -- and the decision rule (4) prefers class 0 exactly when the binary SVM score is positive
      (∀ z : E, inner ℝ (w 1) z + b 1 < inner ℝ (w 0) z + b 0 ↔ 0 < inner ℝ v z + β)) := by sorry

end FoundationsML.MultiClass

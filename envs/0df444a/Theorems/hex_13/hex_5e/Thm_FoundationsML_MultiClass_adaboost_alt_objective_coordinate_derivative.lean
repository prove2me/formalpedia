-- Prove2me | Theorems.hex_13.hex_5e.Thm_FoundationsML_MultiClass_adaboost_alt_objective_coordinate_derivative
-- name    : FoundationsML.MultiClass.adaboost_alt_objective_coordinate_derivative
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:12:49.989224+00:00
-- url     : https://prove2.me/theorems/135e8dc4-8a3d-57a4-814a-933c3ff19078
-- title:
--   Exercise 9.3: differentiability and coordinate derivatives of $G$
-- statement:
--   This is part of Exercise 9.3 of Mohri, Rostamizadeh and Talwalkar, *Foundations of Machine Learning* (2nd ed., p. 237): differentiability of the alternative multi-class boosting objective $G$ of Eq. (9.25), and its directional derivatives along coordinates. These derivatives drive coordinate descent.
--
--   **Setting.**
--   1. $S=((x_1,y_1),\dots,(x_m,y_m))$ is a multi-label sample with $y_i\in\{-1,+1\}^k$.
--   2. $h_1,\dots,h_N:X\times\{1,\dots,k\}\to\mathbb R$ are base hypotheses.
--   3. For $\alpha\in\mathbb R^N$, let $f_\alpha=\sum_j\alpha_jh_j$ and
--   $$G(\alpha)=\sum_{i=1}^m\exp\Big(-\frac1k\sum_{l=1}^ky_i[l]f_\alpha(x_i,l)\Big).$$
--
--   **Statement.**
--   1. $G$ is differentiable on $\mathbb R^N$.
--   2. For every $\alpha$ and every coordinate $j$, the function $t\mapsto G(\alpha+te_j)$ is differentiable at $t=0$, with derivative
--   $$\frac{d}{dt}G(\alpha+te_j)\Big|_{t=0}=-\sum_{i=1}^m\exp\Big(-\frac1k\sum_ly_i[l]f_\alpha(x_i,l)\Big)\cdot\frac1k\sum_{l=1}^ky_i[l]h_j(x_i,l).$$
--
--   In terms of the normalized edge $r(\alpha,j)$ of Exercise 9.3, this derivative equals $-r(\alpha,j)\,G(\alpha)$. So the coordinate with the largest $|r(\alpha,j)|$ is the direction of steepest coordinate descent. This is the selection rule of the coordinate-descent algorithm derived from $G$.
--
--   **Formalization Note.** Labels are Booleans, with `true` read as $+1$, and $e_j$ is `Pi.single j 1`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, p. 237 (PDF p. 254), Exercise 9.3, objective G of Eq. (9.25): 'Discuss the properties of G and derive an algorithm defined by the application of coordinate descent to G'

import Mathlib

namespace FoundationsML.MultiClass

theorem adaboost_alt_objective_coordinate_derivative {X : Type*} (k m N : ℕ) (S : Fin m → X)
    (y : Fin m → Fin k → Bool) (h : Fin N → X × Fin k → ℝ) :
    let G : (Fin N → ℝ) → ℝ := fun a => ∑ i, Real.exp (-((1 / (k : ℝ)) *
      ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, a j * h j (S i, l)))
    Differentiable ℝ G ∧
    ∀ (a : Fin N → ℝ) (j0 : Fin N),
      HasDerivAt (fun t : ℝ => G (a + t • (Pi.single j0 (1 : ℝ) : Fin N → ℝ)))
        (-(∑ i, Real.exp (-((1 / (k : ℝ)) *
          ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, a j * h j (S i, l))) *
          ((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * h j0 (S i, l)))) 0 := by sorry

end FoundationsML.MultiClass

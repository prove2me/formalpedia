-- Prove2me | Theorems.hex_18.hex_a1.Thm_FoundationsML_ModelSelection_sign_classifier_zero_one_loss_identity
-- name    : FoundationsML.ModelSelection.sign_classifier_zero_one_loss_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:58:12.213266+00:00
-- url     : https://prove2.me/theorems/18a151e6-0caa-4cde-9efa-8cabfac1c171
-- title:
--   $1_{f_h(x)\ne y}=1_{yh(x)<0}+1_{h(x)=0\wedge y=-1}\le1_{yh(x)\le0}$
-- statement:
--   The binary classification loss of a real-valued hypothesis (Section 4.7, p. 74).
--
--   For a real-valued hypothesis $h:X\to\mathbb R$, the induced binary classifier is $f_h(x)=+1$ if $h(x)\ge0$ and $f_h(x)=-1$ if $h(x)<0$. For every point $x$ and every label $y\in\{-1,+1\}$,
--   $$1_{f_h(x)\ne y}=1_{y\,h(x)<0}+1_{h(x)=0\,\wedge\,y=-1}\le1_{y\,h(x)\le0}.$$
--
--   This identity defines the loss of a real-valued hypothesis as the binary classification error of its sign, and the inequality $1_{f_h(x)\ne y}\le1_{yh(x)\le0}$ is what allows the zero-one loss to be upper-bounded by a convex surrogate $\Phi(-yh(x))$ with $1_{u\le0}\le\Phi(-u)$, giving $R(h)\le\mathcal L_\Phi(h)$.
--
--   **Formalization Note.** The statement is pointwise: $u$ stands for the score $h(x)$ and the label $y$ is a real number equal to $1$ or $-1$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7 (Convex surrogate losses), p. 74, display defining the loss of h at (x,y)

import Mathlib

namespace FoundationsML.ModelSelection

/-- The zero-one loss of the sign classifier (Mohri, Rostamizadeh & Talwalkar, *Foundations
of Machine Learning*, 2nd ed., 2018, Section 4.7, p. 74): for a score `u = h(x)` and a label
`y ∈ {−1,+1}`, with `f_h(x) = +1` iff `h(x) ≥ 0`,
`1_{f_h(x) ≠ y} = 1_{y h(x) < 0} + 1_{h(x) = 0 ∧ y = −1} ≤ 1_{y h(x) ≤ 0}`. -/
theorem sign_classifier_zero_one_loss_identity (u y : ℝ) (hy : y = 1 ∨ y = -1) :
    (if (if 0 ≤ u then (1 : ℝ) else -1) ≠ y then (1 : ℝ) else 0) =
        (if y * u < 0 then (1 : ℝ) else 0) + (if u = 0 ∧ y = -1 then (1 : ℝ) else 0) ∧
      (if (if 0 ≤ u then (1 : ℝ) else -1) ≠ y then (1 : ℝ) else 0) ≤
        (if y * u ≤ 0 then (1 : ℝ) else 0) := by sorry

end FoundationsML.ModelSelection

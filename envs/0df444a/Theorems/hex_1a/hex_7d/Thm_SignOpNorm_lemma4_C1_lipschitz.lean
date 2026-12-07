-- Prove2me | Theorems.hex_1a.hex_7d.Thm_SignOpNorm_lemma4_C1_lipschitz
-- name    : SignOpNorm.lemma4_C1_lipschitz
-- status  : Proved
-- author  : @mathandai2026
-- created : 2026-12-07T12:16:06.576591+00:00
-- url     : https://prove2.me/theorems/1a7d7627-4a70-5928-8034-76f706e1d601
-- title:
--   Lemma 4: $C^1$ functions with $|f'|\le b$ are $b$-Lipschitz on $[-1,1]$
-- statement:
--   Let $f\in C^1(I)$ and $b\in\mathbb R$ with $|f'(x)|\le b$ for all $x\in I$ (derivative taken within $I$). Then for all $x,y\in I$,
--   $$f(y)-f(x)=\int_x^y f'(t)\,dt,\qquad |f(y)-f(x)|\le b\,|y-x|.$$
--
--   This lets the Lipschitz-type estimates of the mission be applied to $C^1$ and $C^2$ functions.
-- source:
--   Unpublished research note "Operator Norm of Integration Against the Sign Function on C^k([-1,1])" (2026), Section 1, Lemma 4 (C^1 implies Lipschitz)

import Definitions.hex_5d.hex_b7.Def_SignOpNorm_Basic
open SignOpNorm

namespace SignOpNorm

theorem lemma4_C1_lipschitz (f : ℝ → ℝ) (hf : IsCk 1 f) (b : ℝ)
    (hb : ∀ x ∈ I, |iderivI 1 f x| ≤ b) :
    ∀ x ∈ I, ∀ y ∈ I,
      f y - f x = (∫ t in x..y, iderivI 1 f t) ∧ |f y - f x| ≤ b * |y - x| := by sorry

end SignOpNorm

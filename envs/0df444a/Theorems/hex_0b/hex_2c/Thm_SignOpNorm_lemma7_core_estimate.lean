-- Prove2me | Theorems.hex_0b.hex_2c.Thm_SignOpNorm_lemma7_core_estimate
-- name    : SignOpNorm.lemma7_core_estimate
-- status  : Proved
-- author  : @mathandai2026
-- created : 2026-12-07T12:21:57.811478+00:00
-- url     : https://prove2.me/theorems/0b2ca413-a35d-5416-8b8b-2070d8b29dd0
-- title:
--   Lemma 7: core estimate $J(f)\le\Phi(a,b)\le M(a+b)$ for bounded Lipschitz $f$
-- statement:
--   Let $f:I\to\mathbb R$ and $a,b\in\mathbb R$ satisfy, for all $x,y\in I=[-1,1]$,
--   $$|f(x)|\le a,\qquad |f(x)-f(y)|\le b\,|x-y|.$$
--   Then $f$ is continuous on $I$, $a\ge0$, $b\ge0$, and with $h=h_f$, $h_f(x)=f(x)-f(-x)$:
--
--   1. $h(x)\le\min(2a,2bx)$ for $x\in[0,1]$; hence $J(f)\le\Phi(a,b)\le M(a+b)$ and $J(f)\le b$.
--   2. If $J(f)=b$, then $f(x)=f(0)+bx$ for all $x\in I$.
--   3. If $J(f)=M(a+b)$, then $a=c_0b$ and $h(x)=\min(2a,2bx)$ for all $x\in[0,1]$.
--
--   Here $\Phi(a,b)=\int_0^1\min(2a,2bx)\,dx$, $c_0=\sqrt3-1$, $M=4-2\sqrt3$. This is the central estimate behind the cases $k=1$ and $k\ge2.$
-- source:
--   Unpublished research note "Operator Norm of Integration Against the Sign Function on C^k([-1,1])" (2026), Section 1, Lemma 7 (Core estimate)

import Definitions.hex_5d.hex_b7.Def_SignOpNorm_Basic
open SignOpNorm

namespace SignOpNorm

theorem lemma7_core_estimate (f : ℝ → ℝ) (a b : ℝ)
    (ha : ∀ x ∈ I, |f x| ≤ a) (hb : ∀ x ∈ I, ∀ y ∈ I, |f x - f y| ≤ b * |x - y|) :
    ContinuousOn f I ∧ 0 ≤ a ∧ 0 ≤ b ∧
    ((∀ x ∈ Set.Icc (0 : ℝ) 1, hfun f x ≤ min (2 * a) (2 * b * x)) ∧
      J f ≤ Phi a b ∧ Phi a b ≤ M * (a + b) ∧ J f ≤ b) ∧
    (J f = b → ∀ x ∈ I, f x = f 0 + b * x) ∧
    (J f = M * (a + b) →
      a = c0 * b ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, hfun f x = min (2 * a) (2 * b * x)) := by sorry

end SignOpNorm

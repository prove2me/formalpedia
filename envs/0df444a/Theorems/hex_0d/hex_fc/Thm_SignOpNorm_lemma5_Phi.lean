-- Prove2me | Theorems.hex_0d.hex_fc.Thm_SignOpNorm_lemma5_Phi
-- name    : SignOpNorm.lemma5_Phi
-- status  : Proved
-- author  : @mathandai2026
-- created : 2026-12-07T12:17:50.743026+00:00
-- url     : https://prove2.me/theorems/0dfc9e51-4c09-5178-bb72-506c8e434124
-- title:
--   Lemma 5: evaluation of $\Phi(a,b)$ and $\Phi(a,b)\le M(a+b)$
-- statement:
--   Let $a,b\ge0$, $\Phi(a,b)=\int_0^1\min(2a,2bx)\,dx$, $c_0=\sqrt3-1$ and $M=c_0^2=4-2\sqrt3$.
--
--   1. If $b\le a$, then $\Phi(a,b)=b$ and
--   $$M(a+b)-\Phi(a,b)=Ma-(1-M)b\ \ge\ (2M-1)a\ \ge0.$$
--   2. If $a<b$, then
--   $$\Phi(a,b)=2a-\frac{a^2}{b},\qquad M(a+b)-\Phi(a,b)=\frac{(a-c_0b)^2}{b}\ \ge0.$$
--   3. $\Phi(a,b)\le M(a+b)$, with equality if and only if $a=c_0b$. Moreover $\Phi(a,b)\le b$.
--
--   This is the one-variable optimisation that produces the constant $M=4-2\sqrt3$ of the case $k=1$.
-- source:
--   Unpublished research note "Operator Norm of Integration Against the Sign Function on C^k([-1,1])" (2026), Section 1, Lemma 5 (The function Phi)

import Definitions.hex_5d.hex_b7.Def_SignOpNorm_Basic
open SignOpNorm

namespace SignOpNorm

theorem lemma5_Phi (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (b ≤ a →
      Phi a b = b ∧ M * (a + b) - Phi a b = M * a - (1 - M) * b ∧
      (2 * M - 1) * a ≤ M * a - (1 - M) * b ∧ 0 ≤ (2 * M - 1) * a) ∧
    (a < b →
      Phi a b = 2 * a - a ^ 2 / b ∧ M * (a + b) - Phi a b = (a - c0 * b) ^ 2 / b ∧
      0 ≤ (a - c0 * b) ^ 2 / b) ∧
    (Phi a b ≤ M * (a + b) ∧ (Phi a b = M * (a + b) ↔ a = c0 * b) ∧ Phi a b ≤ b) := by sorry

end SignOpNorm

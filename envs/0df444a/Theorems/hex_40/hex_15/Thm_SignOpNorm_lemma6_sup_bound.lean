-- Prove2me | Theorems.hex_40.hex_15.Thm_SignOpNorm_lemma6_sup_bound
-- name    : SignOpNorm.lemma6_sup_bound
-- status  : Proved
-- author  : @mathandai2026
-- created : 2026-12-07T12:19:47.28372+00:00
-- url     : https://prove2.me/theorems/40155c04-ab03-5c36-9a51-71c82a13193f
-- title:
--   Lemma 6: $J(f)\le 2a$ when $|f|\le a$, with equality only for $a=0$
-- statement:
--   Let $f$ be continuous on $I=[-1,1]$ and $a\in\mathbb R$ with $|f(x)|\le a$ for all $x\in I$. Then
--   $$J(f)\le 2a,$$
--   and if $J(f)=2a$, then $a=0$.
--
--   This gives the upper bound and the non-attainment for the case $k=0$.
-- source:
--   Unpublished research note "Operator Norm of Integration Against the Sign Function on C^k([-1,1])" (2026), Section 1, Lemma 6 (Sup bound)

import Definitions.hex_5d.hex_b7.Def_SignOpNorm_Basic
open SignOpNorm

namespace SignOpNorm

theorem lemma6_sup_bound (f : ℝ → ℝ) (hf : ContinuousOn f I) (a : ℝ)
    (ha : ∀ x ∈ I, |f x| ≤ a) :
    J f ≤ 2 * a ∧ (J f = 2 * a → a = 0) := by sorry

end SignOpNorm

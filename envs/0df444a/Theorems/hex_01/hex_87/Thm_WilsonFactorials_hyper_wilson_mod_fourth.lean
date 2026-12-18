-- Prove2me | Theorems.hex_01.hex_87.Thm_WilsonFactorials_hyper_wilson_mod_fourth
-- name    : WilsonFactorials.hyper_wilson_mod_fourth
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T07:16:30.648077+00:00
-- url     : https://prove2.me/theorems/018778e6-7212-5a2a-b0ef-0b26e237ec6d
-- title:
--   Wilson quotients and hyperfactorials modulo $p^4$
-- statement:
--   Let $H(n)=\prod_{k=1}^n k^k$ be the hyperfactorial. Write $W_p=((p-1)!+1)/p$ for the Wilson quotient. For each prime $p\ge 5$, put $C_p=3+6p-8p^3$. Then
--   $$C_p H(p-1)^4\equiv 3-6p^2W_p-3p^3W_p^2\pmod{p^4}.$$
--   Consequently,
--   $$p^3\mid (p-1)!+1\quad\Longleftrightarrow\quad C_p H(p-1)^4\equiv 3\pmod{p^4}.$$
-- source:
--   Independent derivation and AI-assisted Lean formalization. Related result modulo p only: C. Aebi and G. Cairns, Wilson Theorems for Double-, Hyper-, Sub- and Super-factorials (2013), Theorem 5, p. 7, https://arxiv.org/abs/1302.3676. No priority claim.

import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Definitions.hex_fd.hex_26.Def_WilsonFactorials

theorem WilsonFactorials.hyper_wilson_mod_fourth (p : ℕ) (hp : p.Prime) (ho : 3 < p) :
    let H := WilsonFactorials.hyperFactorial (p - 1)
    let W := ((p - 1).factorial + 1) / p
    let C := 3 + 6*(p : ℤ) - 8*(p : ℤ)^3
    (C * (H : ℤ)^4 ≡ 3 - 6*(p : ℤ)^2 * W - 3*(p : ℤ)^3 * (W : ℤ)^2 [ZMOD (p : ℤ)^4]) ∧
    (p^3 ∣ (p - 1).factorial + 1 ↔ C * (H : ℤ)^4 ≡ 3 [ZMOD (p : ℤ)^4]) := by sorry

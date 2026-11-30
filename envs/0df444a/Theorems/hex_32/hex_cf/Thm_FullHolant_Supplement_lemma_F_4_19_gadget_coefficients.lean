-- Prove2me | Theorems.hex_32.hex_cf.Thm_FullHolant_Supplement_lemma_F_4_19_gadget_coefficients
-- name    : FullHolant.Supplement.lemma_F_4_19_gadget_coefficients
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:56:54.828508+00:00
-- url     : https://prove2.me/theorems/32cf0f3d-20ae-54e6-9831-5b5658a40790
-- title:
--   Lemma F.4.19 (two-copy gadget) — two equal bits exist, signs agree on an even joined set, $\tilde q = \lambda(\delta_{0000} + \rho\,\delta_{1111})$
-- statement:
--   In Lemma F.4.19, a CP factor $\tilde h = c_0\delta_a + c_1\delta_{\bar a}$ of even arity $2k \ge 4$ (with $c_0c_1 \neq 0$) is used to build a quaternary gadget from two copies of $h$ joined on a set $J$ of $2k-2$ positions. The following three facts make the construction work.
--
--   1. **Two equal bits.** Every string $a \in \mathbb F_2^n$ with $n \ge 3$ has two distinct positions $i \neq j$ with $a_i = a_j$.
--   2. **Signs agree on an even set.** If $m = |J|$ is even and $w = \mathrm{wt}(a|_J) \le m$, then $\mathrm{wt}(\bar a|_J) = m - w$ and
--   $$(-1)^{m-w} = (-1)^w.$$
--   3. **Gadget coefficients.** With $m$ even and $c_0 \neq 0$, the coefficient of $\delta_{1111}$, namely $2^m(-1)^{m-w}c_1^2$, equals $\lambda\rho$, where
--   $$\lambda = 2^m(-1)^w c_0^2, \qquad \rho = (c_1/c_0)^2.$$
--   Hence $\tilde q = \lambda(\delta_{0000} + \rho\,\delta_{1111})$.
--
--   The factor $2^m$ comes from the $m$ joined Walsh edges, each contributing $2$, and $(-1)^{\mathrm{wt}}$ comes from the $Z$ part of the edge kernel $2Z$.
--
--   **Formalization Note.** Item 3 is the scalar identity behind the displayed formula. The tensor-level gadget is not formalized here.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.4.19 ('Choose two positions at which a has the same bit ... Since |J| = 2k − 2 is even, their signs agree. Thus the quaternary gadget output q has q̃ = λ(δ_0000 + ρδ_1111), ρ = (c1/c0)^2, λ = 2^{2k−2}(−1)^{wt(a|J)} c0^2 ≠ 0.'), pp.F-24–F-25 (PDF pp.42–43).

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace FullHolant.Supplement

theorem lemma_F_4_19_gadget_coefficients :
    (∀ (n : ℕ) (x : Fin n → Bool), 3 ≤ n → ∃ i j : Fin n, i ≠ j ∧ x i = x j) ∧
    (∀ m w : ℕ, Even m → w ≤ m → ((-1 : ℂ) ^ (m - w) = (-1) ^ w)) ∧
    (∀ (m w : ℕ) (c₀ c₁ : ℂ), Even m → w ≤ m → c₀ ≠ 0 →
      (2 : ℂ) ^ m * (-1) ^ (m - w) * c₁ ^ 2 =
        ((2 : ℂ) ^ m * (-1) ^ w * c₀ ^ 2) * (c₁ / c₀) ^ 2) := by sorry

end FullHolant.Supplement

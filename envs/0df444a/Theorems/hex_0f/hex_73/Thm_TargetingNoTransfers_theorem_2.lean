-- Prove2me | Theorems.hex_0f.hex_73.Thm_TargetingNoTransfers_theorem_2
-- name    : TargetingNoTransfers.theorem_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:50:49.8786+00:00
-- url     : https://prove2.me/theorems/0f734545-a5e6-5494-ae22-832101cb1ffe
-- title:
--   Theorem 2 — two goods: pure options optimal iff (8) for all a < θ⁰₂ < b; otherwise two pure options and one bundle are optimal
-- statement:
--   Let $N=2$, let the primitives satisfy the standing assumptions, and let $(q,x)$ be the pure option mechanism with indifferent type $\theta^0$.
--   1. For all $a,b\in(0,1)$ with $a<\theta^0_2<b$ there are unique $m_a,m_b>0$ with $m_a\varphi(a)+m_b\varphi(b)=s$ (7).
--   2. The pure option mechanism is optimal if and only if, for all such $a,b$ and the weights of (7), $m_aw(a)+m_bw(b)\le\frac{s_1}{\varphi_1(\theta^0_2)}\,w(\theta^0_2)$ (8).
--   3. Otherwise there are $r_1,r_2,b_1,b_2>0$ and an optimal mechanism that gives every type a favourite option of the menu $\{r_1$ of good $1\}$, $\{r_2$ of good $2\}$, $\{b_1$ of good 1 and $b_2$ of good $2\}$ (9) and uses exactly the supply $s$.
--
--   Differences from the source:
--   - generalization: primitives derived from a value distribution F (λ(Θ) = E[Σ_j V_j | Θ], G the law of Θ = V/Σ_j V_j) → abstract primitives P = (λ, g, s) with P.Standing: λ measurable, 0 ≤ λ ≤ C on Γ, λ > 0 G-a.e.; g a density of G on Γ satisfying Assumption 1; reason: the captain brief allows abstract primitives; every F-derived triple has these properties (λ bounded because V is, positive because F({0}) = 0), so the source statement is the special case
--   - reading: supplies s > 0 → every coordinate s_i > 0 (s ≫ 0); reason: Definition 1 needs q ∈ R^N_{++} with all supplies binding; Proposition 3 and Lemma 12 state s ≫ 0 and footnote 7 treats zero coordinates separately
--   - encoding: g ∈ H¹(Γ) (Assumption 1) with boundary and interface integrals taken with the Sobolev trace of g (p. 44) → the weak gradient (P.grad, weak-derivative identity against smooth test functions compactly supported in Γ°) and the trace (P.tr, Green's identity of Theorem 5 on Γ and on every pure-option region Γ_i(q)) are carried as data; reason: Mathlib has no Sobolev spaces or traces; for g ∈ H¹ these objects exist and are unique a.e. (the quasi-continuous representative is the trace on every such face), so no instance is excluded
--   - encoding: points and allocations in R^N, goods 1,…,N, m and σ the (N−1)- and (N−2)-dimensional Lebesgue/Hausdorff measures → EuclideanSpace ℝ (Fin N), goods Fin N, m and σ the normalized Hausdorff measures (ω_d/2^d)·μH[d]; reason: Hausdorff measure needs the Euclidean metric; the normalization makes μH[d] the d-dimensional surface measure
--   - encoding: allocation rules x : Γ → R^N_+ (measurability implicit in the integrals of (S'), (O')) → components of x are G-integrable (which carries a.e.-strong measurability); integrals of (S') are componentwise Bochner integrals; reason: a non-integrable rule cannot satisfy (S') in the paper's sense; this rules out the Bochner junk value 0
--   - encoding: two goods, types θ = (1 − θ₂, θ₂), θ₂ ∈ [0, 1] → N = 2, goods Fin 2 (index 1 is good 2), θ₂ = θ 1, θ⁰₂ = theta0 q 1; reason: Lean convention; same instances
--   - reading: 'let m_a, m_b > 0 be the unique weights satisfying (7)' → a first conclusion: for every a, b ∈ (0,1) with a < θ⁰₂ < b such weights exist and are unique; reason: the presupposition is asserted by the theorem (footnote 6)
--   - reading: an optimal mechanism that offers two pure options and one bundle (9), supply constraints binding → r₁, r₂, b₁, b₂ > 0 and an optimal x₃ giving each type a favourite element of the menu (9), with ∫ x₃ dG = s; reason: a 'pure option' and a 'bundle' have positive quantities; binding supplies are ∫ x₃ dG = s
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Theorem 2, p. 22

import Mathlib
import Definitions.hex_d4.hex_31.Def_TargetingNoTransfers_PureOption
import Definitions.hex_80.hex_a4.Def_TargetingNoTransfers_TwoGoods

open MeasureTheory

namespace TargetingNoTransfers

/-- **Theorem 2** (Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7, Theorem 2, p. 22). (Two goods.) For any `a, b ∈ (0, 1)` with
`a < θ⁰_2 < b`, let `m_a, m_b > 0` be the unique weights with `m_a φ(a) + m_b φ(b) = s` (7). The
pure option mechanism is optimal if and only if, for every such `a, b`,
`m_a w(a) + m_b w(b) ≤ (s_1/φ_1(θ⁰_2)) w(θ⁰_2)` (8). Otherwise there is an optimal mechanism
offering two pure options and one bundle, `{r_1 of good 1}, {r_2 of good 2}, {b_1 of good 1 and
b_2 of good 2}` (9), with quantities such that the supply constraints bind when agents choose
their favourite option.

**Formalization Note.**
* `N = 2`, goods `Fin 2` (`θ 1` is `θ_2`); `(q, x)` is the pure option mechanism and `θ⁰_2 =
  theta0 q 1`.
* The existence and uniqueness of `(m_a, m_b)` presupposed by (7) is stated as the first
  conclusion.
* The three-option mechanism `x₃` solves Problem 1, gives every type a favourite option of the
  menu (9) (all four quantities positive: two pure options and a bundle), and exhausts supply.
-/
theorem theorem_2 (P : Primitives 2) (hP : P.Standing) (q : Pt 2) (x : Pt 2 → Pt 2)
    (hx : IsPureOptionMech P.G P.s q x) :
    (∀ a b : ℝ, 0 < a → b < 1 → a < theta0 q 1 → theta0 q 1 < b →
      ∃! m : ℝ × ℝ, 0 < m.1 ∧ 0 < m.2 ∧ m.1 • phi2 P a + m.2 • phi2 P b = P.s) ∧
    (IsOptimal1 P.G P.lam P.s x ↔
      ∀ a b ma mb : ℝ, 0 < a → b < 1 → a < theta0 q 1 → theta0 q 1 < b → 0 < ma → 0 < mb →
        ma • phi2 P a + mb • phi2 P b = P.s →
        ma * w2 P a + mb * w2 P b ≤ P.s 0 / phi2 P (theta0 q 1) 0 * w2 P (theta0 q 1)) ∧
    (¬ IsOptimal1 P.G P.lam P.s x →
      ∃ r₁ r₂ b₁ b₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧ 0 < b₁ ∧ 0 < b₂ ∧
        ∃ x₃ : Pt 2 → Pt 2, IsOptimal1 P.G P.lam P.s x₃ ∧
          (∀ θ ∈ simplex 2, x₃ θ ∈ menu3 r₁ r₂ b₁ b₂ ∧
            ∀ z ∈ menu3 r₁ r₂ b₁ b₂, dot θ z ≤ dot θ (x₃ θ)) ∧
          ∀ i, ∫ θ, x₃ θ i ∂P.G = P.s i) := by sorry

end TargetingNoTransfers

-- Prove2me | Theorems.hex_17.hex_f7.Thm_SFTvsICL_theorem_d_4
-- name    : SFTvsICL.theorem_d_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:02:07.365021+00:00
-- url     : https://prove2.me/theorems/17f72d48-aab8-55c4-8504-bce2bda0ec80
-- title:
--   Theorem D.4 — equilibrium of the two-type game: threshold structure through e, f, g and the separators
-- statement:
--   Consider the two-type game with errors (4.2), $\alpha=1$, $T(t_1)=q$, $T(t_2)=1-q$ ($0<q<1$), $h(x)=x^2$, $0<R_{\rm ICL}<R_{\rm SFT}$ and $p>0$, with feasible types. Let $e,f,g$ be the aggregate demands (all SFT; $t_1$ SFT and $t_2$ ICL; all ICL). "$H^*=H_0$" means that an equilibrium exists and every equilibrium has $p+R^{*2}=H_0$, i.e. $R^*=\sqrt{H_0-p}$. "The root of $H=\varphi(H)^2+p$" is its unique positive root.
--
--   If $H^*_{\rm sep}(t_2)<H^*_{\rm sep}(t_1)$:
--   1. if $H^*_{\rm sep}(t_2)>e(H^*_{\rm sep}(t_2))^2+p$, then $H^*$ is the root of $H=e(H)^2+p$;
--   2. if $f(H^*_{\rm sep}(t_2))^2+p\le H^*_{\rm sep}(t_2)\le e(H^*_{\rm sep}(t_2))^2+p$, then $H^*=H^*_{\rm sep}(t_2)$;
--   3. if $H^*_{\rm sep}(t_2)<f(H^*_{\rm sep}(t_2))^2+p$ and $f(H^*_{\rm sep}(t_1))^2+p<H^*_{\rm sep}(t_1)$, then $H^*$ is the root of $H=f(H)^2+p$;
--   4. if $g(H^*_{\rm sep}(t_1))^2+p\le H^*_{\rm sep}(t_1)\le f(H^*_{\rm sep}(t_1))^2+p$, then $H^*=H^*_{\rm sep}(t_1)$;
--   5. if $H^*_{\rm sep}(t_1)<g(H^*_{\rm sep}(t_1))^2+p$, then $H^*$ is the root of $H=g(H)^2+p$.
--
--   If $H^*_{\rm sep}(t_2)=H^*_{\rm sep}(t_1)$: cases 1 and 3 above hold with $e$ and $g$, and case 2 reads: if $g(H^*_{\rm sep}(t_2))^2+p\le H^*_{\rm sep}(t_2)\le e(H^*_{\rm sep}(t_2))^2+p$, then $H^*=H^*_{\rm sep}(t_2)$.
--
--   Differences from the source:
--   - reading: 'H* at equilibrium is the root of H = e(H)² + p', 'H* = H*_sep(t₂)'; R* = √(H* − p) → the equation has a unique positive root H₀, an equilibrium exists, and every equilibrium has p + R*² = H₀ (EqHIs); reason: the theorem characterizes the equilibrium; R* ≥ 0 and p + R*² = H* give R* = √(H* − p)
--   - reading: two types with T(t₁) = q, T(t₂) = 1 − q; H*_sep(t₁), H*_sep(t₂) the separators → 0 < q < 1; the separators are given as positive roots Hs₁, Hs₂ of ψ(t₁, ·), ψ(t₂, ·); reason: both types are present; the theorem presupposes the separators (they exist when r_i < d_i)
--   - reading: user type t = (d, r, σ̄, σ̃, m, π, τ) in 'any compact, feasible subset of these parameters' (p. 15); 'feasible' is not defined → t ∈ ℝ⁷ with 0 < d, 0 ≤ r ≤ d, σ̄ ≥ 0, σ̃ > 0 and m, π, τ > 0 (IsFeasibleType); d and r are real parameters; reason: m, π, τ > 0 is Assumption 3.5 (p. 13); σ̃ > 0 is the noise level of (2.3) (at σ̃ = 0 the ICL error drops discontinuously and no best response exists); Section 4 lets r range over the interval [0, d] (pp. 19–20); every type space with integer d, r is a special case
--   - reading: R_a units of resource per sample with R_SFT > R_ICL (p. 9) → 0 < R_ICL < R_SFT; reason: a per-sample resource amount is positive; with R_ICL = 0 ICL samples are free and the ICL best response does not exist
--   - encoding: (4.2) with α = 1: E_SFT(N) = 2σ̃²d/N, lim_{N↓0} E_SFT(N) = +∞ (p. 17); Φ_a(H) = min_{N ≥ 0}, N_a(H) = argmin → err42 with E_SFT(0) = ⊤ if σ̃²d > 0 and 0 otherwise; Φ_a(H) is the EReal infimum over N ≥ 0; N_a(H) is the predicate IsOptN (N is a minimizer); reason: the limit value at N = 0; identical for N > 0; the infimum is the minimum where it is attained
--   - encoding: policy profile: a measurable π : T → Δ(A × [0, ∞)); optimality π*_t(BR(t, R*)) = 1 for T-a.e. t; consistency R* = R(π*), R* ∈ ℝ (Definition 2.1, p. 9) → π a Markov kernel; for T-a.e. t, π_t-almost every action is a best response; the congestion (2.7) is a lower integral in ℝ≥0∞ equal to R* : ℝ≥0; reason: a Markov kernel is a measurable map into probability measures; R(π) ≥ 0, so a real R* = R(π*) is nonnegative; the lower integral has no junk value
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Theorem D.4, pp. 52–53 (full version of Theorem 4.7, p. 23)

import Mathlib
import Definitions.hex_f9.hex_df.Def_SFTvsICL_Homog

namespace SFTvsICL

open scoped NNReal

/-- **Theorem D.4** (arXiv:2607.14371v1, pp. 52–53; full version of Theorem 4.7, p. 23). Two-type
game (errors (4.2), `α = 1`, `T(t₁) = q`, `T(t₂) = 1 − q`, `h(x) = x²`, `R_SFT > R_ICL`), with
type separators `H*_sep(t₁)`, `H*_sep(t₂)` and the aggregate demands `e, f, g`. Writing
"`H* = H₀`" for: an equilibrium exists and every equilibrium has `p + R*² = H₀` (so
`R* = √(H₀ − p)`), and "the root of `H = φ(H)² + p`" for its unique positive root:
if `H*_sep(t₂) < H*_sep(t₁)`,
1. `H*_sep(t₂) > e(H*_sep(t₂))² + p` ⟹ `H*` is the root of `H = e(H)² + p`;
2. `f(H*_sep(t₂))² + p ≤ H*_sep(t₂) ≤ e(H*_sep(t₂))² + p` ⟹ `H* = H*_sep(t₂)`;
3. `H*_sep(t₂) < f(H*_sep(t₂))² + p` and `f(H*_sep(t₁))² + p < H*_sep(t₁)` ⟹ `H*` is the root of
   `H = f(H)² + p`;
4. `g(H*_sep(t₁))² + p ≤ H*_sep(t₁) ≤ f(H*_sep(t₁))² + p` ⟹ `H* = H*_sep(t₁)`;
5. `H*_sep(t₁) < g(H*_sep(t₁))² + p` ⟹ `H*` is the root of `H = g(H)² + p`;
and if `H*_sep(t₂) = H*_sep(t₁)`, cases 1–3 hold with `e` and `g` (case 2:
`g(H*_sep(t₂))² + p ≤ H*_sep(t₂) ≤ e(H*_sep(t₂))² + p`). -/
theorem theorem_d_4 (t1 t2 : UserType) (ht1 : IsFeasibleType t1) (ht2 : IsFeasibleType t2)
    (q RI RS p : ℝ) (hq : 0 < q) (hq1 : q < 1) (hRI : 0 < RI) (hRS : RI < RS) (hp : 0 < p)
    (Hs1 Hs2 : ℝ) (h1 : IsSepRoot t1 RI RS Hs1) (h2 : IsSepRoot t2 RI RS Hs2) :
    let G := twoGame t1 t2 q RI RS p
    let e := eFun t1 t2 q RS
    let f := fFun t1 t2 q RI RS
    let g := gFun t1 t2 q RI
    (Hs2 < Hs1 →
      (e Hs2 ^ 2 + p < Hs2 → ∃ H0, IsUniqueRootSq e p H0 ∧ EqHIs G p H0) ∧
      (f Hs2 ^ 2 + p ≤ Hs2 ∧ Hs2 ≤ e Hs2 ^ 2 + p → EqHIs G p Hs2) ∧
      (Hs2 < f Hs2 ^ 2 + p ∧ f Hs1 ^ 2 + p < Hs1 → ∃ H0, IsUniqueRootSq f p H0 ∧ EqHIs G p H0) ∧
      (g Hs1 ^ 2 + p ≤ Hs1 ∧ Hs1 ≤ f Hs1 ^ 2 + p → EqHIs G p Hs1) ∧
      (Hs1 < g Hs1 ^ 2 + p → ∃ H0, IsUniqueRootSq g p H0 ∧ EqHIs G p H0)) ∧
    (Hs2 = Hs1 →
      (e Hs2 ^ 2 + p < Hs2 → ∃ H0, IsUniqueRootSq e p H0 ∧ EqHIs G p H0) ∧
      (g Hs2 ^ 2 + p ≤ Hs2 ∧ Hs2 ≤ e Hs2 ^ 2 + p → EqHIs G p Hs2) ∧
      (Hs2 < g Hs2 ^ 2 + p → ∃ H0, IsUniqueRootSq g p H0 ∧ EqHIs G p H0)) := by sorry

end SFTvsICL

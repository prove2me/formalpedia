-- Prove2me | Theorems.hex_1f.hex_5a.Thm_CarbonPricingTraffic_theorem_5_1
-- name    : CarbonPricingTraffic.theorem_5_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:34:54.005699+00:00
-- url     : https://prove2.me/theorems/1f5a3a64-0636-5619-adca-e3703a563777
-- title:
--   Theorem 5.1 — a continuous piecewise affine equilibrium curve with O(2^{|I||E|}(K+1)^{|E|}) breakpoints, computable for rational data
-- statement:
--   There is a constant $C>0$ such that: (a) for every well-formed Section 5 network (separable, continuous, strictly increasing piecewise affine costs (10) with $K+1$ parts per edge, one externality class) there is a continuous piecewise affine curve $\lambda\mapsto x(\lambda)\in\mathbb R^{I\times E}$ on $[0,\infty)$ with at most $C\cdot2^{|I||E|}(K+1)^{|E|}$ breakpoints such that, for every $\lambda\ge0$, $x(\lambda)$ is the commodity–edge flow of a Wardrop equilibrium in $\mathrm{WE}(\lambda)$; and (b) there is a computable map on bit strings that, on the encoding of every well-formed rational network, outputs rational knots $0=t_0<\dots<t_n$, $n\le C\cdot2^{|I||E|}(K+1)^{|E|}$, and rational commodity–edge flows $X_0,\dots,X_n$ whose interpolating curve (affine between knots, constant from $t_n$ on) maps every $\lambda\ge0$ to the commodity–edge flow of an equilibrium in $\mathrm{WE}(\lambda)$.
--
--   Differences from the source:
--   - encoding: directed graph G = (V, E), commodities I → nodes Fin nV, edges Fin nE with tail/head, commodities Fin nI (PANetwork); reason: every finite network is isomorphic to one indexed by Fin; simple paths are duplicate-free node-simple edge walks
--   - generalization: a_{e,k} > 0, b_{e,k}, g_e rational constants in (10) → real data in clause (a); rational data in the computation clause (b); reason: the existence and breakpoint claims do not use rationality; rational networks are a special case
--   - encoding: x(λ) ∈ WE(λ) for a commodity–edge flow x(λ) ∈ ℝ^{I×E} → x(λ) = ceFlow y for some path flow y ∈ WE(λ); reason: WE is defined for path flows (Definition 2.1); Section 5 writes flows as commodity–edge flows (p. 26)
--   - reading: O(2^{|I||E|}(K+1)^{|E|}) breakpoints → ∃ C > 0 (before all networks), n ≤ C·2^{|I||E|}(K+1)^{|E|}; reason: the O(·) is uniform over instances (the proof counts edge states)
--   - reading: for rational input data the function λ ↦ x(λ) can be computed exactly in finite time → one Computable map on bit strings outputs rational knots and flows of an interpolating equilibrium curve with the same breakpoint bound; reason: a piecewise affine curve is computed by outputting its knots and values (proof of Theorem 5.1, pp. 30–31); 'finite time' is computability
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 5.1, p. 27

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Definitions.hex_09.hex_ca.Def_CarbonPricingTraffic_Computation

namespace CarbonPricingTraffic

/-- **Theorem 5.1** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, Theorem 5.1, p. 27). For a single externality class and separable,
piecewise affine, continuous and strictly increasing cost functions `c^λ_e` of the form (10), there
is a continuous, piecewise affine function `λ ↦ x(λ)` mapping every `λ ≥ 0` to a Wardrop
equilibrium flow `x(λ) ∈ WE(λ)`. Furthermore, the function has `O(2^{|I||E|}(K+1)^{|E|})`
breakpoints. For rational input data, the function `λ ↦ x(λ)` can be computed exactly in finite
time.

**Formalization Note.** Networks and costs as in `Def_CarbonPricingTraffic_PiecewiseAffine`
(`WellFormed`: Section 2 and (10)); the data of the first clause are real. `x(λ)` is a
commodity–edge flow (p. 26) and `x(λ) ∈ WE(λ)` means it is the commodity–edge flow of a path flow
in `WE(λ)`. The `O(·)` bound has one constant `C` for all networks (stated before them). The
computation clause: one computable map on bit strings (`Computable`) sends the binary encoding of
every well-formed rational network to the encoding of knots `0 = t_0 < … < t_n` (rational) and
rational commodity–edge flows `X_0, …, X_n` such that the curve interpolating them (affine between
knots, constant from `t_n` on) maps every `λ ≥ 0` to an equilibrium flow, with `n` within the same
bound. -/
theorem theorem_5_1 :
    ∃ C : ℝ, 0 < C ∧
      (∀ (N : PANetwork) (hN : N.WellFormed),
        ∃ (x : ℝ → Fin N.nI × Fin N.nE → ℝ) (n : ℕ),
          (∀ s : ℝ, 0 ≤ s → ∃ y ∈ N.WEq hN s, N.ceFlow y = x s) ∧
          IsContPiecewiseAffine x n ∧
          (n : ℝ) ≤ C * 2 ^ (N.nI * N.nE) * ((N.K : ℝ) + 1) ^ N.nE) ∧
      ∃ alg : List Bool → List Bool, Computable alg ∧
        ∀ (D : RatNetwork) (hD : D.toPANetwork.WellFormed),
          ∃ (n : ℕ) (t : Fin (n + 1) → ℚ) (X : Fin (n + 1) → Fin D.nI × Fin D.nE → ℚ),
            alg D.encode = encCurve n t X ∧ t 0 = 0 ∧ StrictMono t ∧
            (n : ℝ) ≤ C * 2 ^ (D.nI * D.nE) * ((D.K : ℝ) + 1) ^ D.nE ∧
            ∀ f : ℝ → Fin D.nI × Fin D.nE → ℝ,
              IsInterpolant f (fun k => (t k : ℝ)) (fun k ie => (X k ie : ℝ)) →
                ∀ s : ℝ, 0 ≤ s → ∃ y ∈ D.toPANetwork.WEq hD s, D.toPANetwork.ceFlow y = f s := by sorry

end CarbonPricingTraffic
